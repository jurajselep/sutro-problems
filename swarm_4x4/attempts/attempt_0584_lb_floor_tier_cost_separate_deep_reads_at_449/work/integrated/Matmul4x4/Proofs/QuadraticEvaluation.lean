import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.QuadraticEvaluation

open Spec Algebra Pigeonhole SpaceTime TierDecomp CutwidthM1 LoomisWhitney
open DependencyPaths SuffixTrace RankLossPivots RankLossGates FourUse

private def cancelSeed (project : Poly → Nat → Bool) (observe : Poly → Bool)
    (seed : Nat → Bool) (v : Poly) (j : Nat) : Bool :=
  bxor (project v j) (observe v && seed j)

private theorem cancelSeed_add (project : Poly → Nat → Bool) (observe : Poly → Bool)
    (seed : Nat → Bool) (op : Poly → Poly → Poly)
    (hp : ∀ x y, project (op x y) = portSpace.add (project x) (project y))
    (ho : ∀ x y, observe (op x y) = bxor (observe x) (observe y))
    (x y : Poly) :
    cancelSeed project observe seed (op x y) =
      portSpace.add (cancelSeed project observe seed x) (cancelSeed project observe seed y) := by
  funext j
  simp only [cancelSeed, hp, ho, portSpace]
  cases project x j <;> cases project y j <;> cases observe x <;>
    cases observe y <;> cases seed j <;> rfl

/-- A quadratic observation that detects the pivot exclusively allows
its projected value to be eliminated while preserving the target witnesses. -/
theorem observed_pivot_suffix_reads (p : Program) (S : Nat)
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hne : ∃ u, dual (unitVec u) = true)
    {pre tail : List Inst} {i : Inst} {m next f : Mem} {c cn cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c i = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u))
    (hkill : ∀ x ∈ pureReads next tail, dual x = false)
    (observe : Poly → Bool)
    (oa : ∀ x y, observe (polyAdd x y) = bxor (observe x) (observe y))
    (os : ∀ x y, observe (polySub x y) = bxor (observe x) (observe y))
    (oout : ∀ idx < 16, observe (nthDef [] (expectedMatmulOutputs 4) idx) = false)
    (ogate : ∀ x y z, ValidDeg x → ValidDeg y → polyMulChecked x y = some z →
      (qOfPoly x = qZero → dual (lOfPoly x) = false) →
      (qOfPoly y = qZero → dual (lOfPoly y) = false) → observe z = false)
    (hmul : isMulInst i = true)
    (oseed : observe ((memGet next (instDst i)).getD []) = true) :
    36 - S ≤ countGt S (allSrcs (i :: tail)) + exitReadsAbove S p := by
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz hne
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hout := (collectOutputs_props p.outputs hcol).2.1
  let base := rankLossProjection dual coord
  let pivot := ((memGet next (instDst i)).getD [])
  let proj := cancelSeed base observe (base pivot)
  have noLinear : lOfPoly pivot = vZero := by
    cases i with
    | mul d a b =>
      obtain ⟨x,y,z,hx,hy,hprod,rfl⟩ := stepInst_mul_inv hs
      simpa [pivot, instDst, memGet_memSet_eq] using
        (polyMulChecked_props (hd a x hx) (hd b y hy) hprod).2.1
    | add | sub | copy => contradiction
  have same (v : Poly) (h : observe v = false) : proj v = base v := by
    funext j
    simp [proj, cancelSeed, h, bxor_false]
  have gate : ∀ before j after mb ma cb ca, i :: tail = before ++ j :: after →
      runOps m c before = some (mb,cb) → stepInst mb cb j = some (ma,ca) →
      MulPorts proj [] j mb ma := by
    intro before j after mb ma cb ca he hb hj hm v hv
    suffices hz' : proj v = portSpace.zero by rw [hz']; exact inSpan_zero _ _
    cases before with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      simp only [runOps,Option.some.injEq,Prod.mk.injEq] at hb
      obtain ⟨rfl,rfl⟩ := hb
      rw [hs, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl,rfl⟩ := hj
      have eq : pivot = v := by simp [pivot, hv]
      have hseen : observe pivot = true := oseed
      funext k
      change bxor (base v k) (observe v && base pivot k) = false
      rw [← eq, hseen, Bool.true_and, bxor_self]
    | cons x before =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      simp only [runOps,hs] at hb
      have hvd := runOps_preserves_validDeg before hb (stepInst_preserves_validDeg hd hs)
      cases j with
      | mul d s t =>
        have killed (a w) (ha' : a ∈ instSrcs (.mul d s t))
            (hw : memGet mb a = some w) (hq : qOfPoly w = qZero) :
            dual (lOfPoly w) = false :=
          hkill _ (he ▸ read_mem before after hb hj ha' hw hq)
        obtain ⟨x,y,z,hx,hy,hprod,rfl⟩ := stepInst_mul_inv hj
        simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
        subst v
        rw [same z (ogate x y z (hvd s x hx) (hvd t y hy) hprod
          (killed s x (by simp [instSrcs]) hx) (killed t y (by simp [instSrcs]) hy))]
        exact product_projects_zero dual coord hz ha hvd hj killed (by simp [memGet_memSet_eq])
      | add | sub | copy => contradiction
  have hcut := certified_suffix_reads p (i :: tail) S 36 proj
    (cancelSeed_add base observe (base pivot) polyAdd (rankLossProjection_add dual coord ha) oa)
    (cancelSeed_add base observe (base pivot) polySub (rankLossProjection_sub dual coord ha) os)
    [] hrpost hout gate witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      have outputs : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v → InSpan portSpace gs (base v) := by
        intro a ha' v hv
        obtain ⟨idx,hidx,he⟩ := exists_nthDef_of_mem 0 p.outputs ha'
        have hh := (collectOutputs_props p.outputs hcol).2.2 idx hidx
        have hi : idx < 16 := by
          have hlen := (collectOutputs_props p.outputs hcol).1
          rw [expectedMatmulOutputs4_len] at hlen
          omega
        have hm : v = nthDef [] (expectedMatmulOutputs 4) idx := by
          rw [he, hv] at hh
          exact Option.some.inj hh
        simpa only [same v (hm ▸ oout idx hi)] using hfinal a ha' v hv
      have seedSpan : InSpan portSpace gs (base pivot) := by
        apply contraction_ports_span p hcol dual coord row col hcols gs outputs
        intro j hj
        rcases hj with hj | hj
        · simp [base, rankLossProjection, hj, noLinear, vZero]
        · have hj₁ : ¬ j < 32 := by omega
          have hj₂ : ¬ j - 32 < 4 := by omega
          simp [base, rankLossProjection, hj₁, hj₂]
      apply witnesses_span p hcol dual coord row col hcols _ hfull gs _ outputs
      intro u hu
      obtain ⟨before,j,after,mb,cb,a,v,he,hb,ha',hv,hq,rfl⟩ := reads_source hrpost hu
      have h := hreads before j after mb cb a v he hb ha' hv
      have eq : base v = linearPorts (lOfPoly v) := by
        funext k
        by_cases hk : k < 32
        · simp [base, hk, rankLossProjection, linearPorts]
        · simp only [base, rankLossProjection, linearPorts, dite_eq_right hk, hq]
          split
          · exact hz
          · rfl
      rw [← eq]
      cases ho : observe v
      · rwa [same v ho] at h
      · have cancel : portSpace.add (proj v) (base pivot) = base v := by
          funext k
          change bxor (bxor (base v k) (observe v && base pivot k)) (base pivot k) = base v k
          rw [ho, Bool.true_and, bxor_assoc, bxor_self, bxor_false]
        rw [← cancel]
        exact inSpan_add _ _ h seedSpan)
  simpa only [List.length_nil, Nat.add_zero] using hcut

private theorem singleton_of_length {m : Monom} (h : m.length = 1) :
    ∃ a, m = [a] := by
  cases m with
  | nil => simp at h
  | cons a rest =>
    cases rest with
    | nil => exact ⟨a, rfl⟩
    | cons b rest => simp at h

private theorem list1_beq (a b : Nat) : ([a] == [b]) = (a == b) := by simp

private theorem square_inner (u a : Nat) (c : Int) (q : Poly)
    (hq : ∀ mc ∈ q, mc.1.length = 1) :
    q.foldr (fun mc z =>
      bxor (monomMul [a] mc.1 == [u,u] && (intOdd c && intOdd mc.2)) z) false =
      ((a == u && intOdd c) && coeffMod2 [u] q) := by
  induction q with
  | nil => simp
  | cons mc q ih =>
    obtain ⟨m,d⟩ := mc
    obtain ⟨b,rfl⟩ := singleton_of_length (hq (m,d) (List.Mem.head _))
    simp only [List.foldr_cons, coeffMod2_cons, monomMul_singletons, list1_beq]
    rw [ih (fun mc h => hq mc (List.Mem.tail _ h))]
    have key : ((if a ≤ b then [a,b] else [b,a]) == [u,u]) = (a == u && b == u) := by
      split <;> simp [Bool.and_comm]
    rw [key]
    cases (a == u) <;> cases (b == u) <;> cases (intOdd c) <;>
      cases (intOdd d) <;> cases (coeffMod2 [u] q) <;> rfl

private theorem square_outer (u : Nat) (p q acc : Poly)
    (hp : ∀ mc ∈ p, mc.1.length = 1) (hq : ∀ mc ∈ q, mc.1.length = 1) :
    coeffMod2 [u,u] (p.foldl (fun acc mc => q.foldl (fun acc mc' =>
      polyInsert (monomMul mc.1 mc'.1) (mc.2 * mc'.2) acc) acc) acc) =
      bxor (coeffMod2 [u,u] acc) (coeffMod2 [u] p && coeffMod2 [u] q) := by
  induction p generalizing acc with
  | nil => exact (bxor_false _).symm
  | cons mc p ih =>
    obtain ⟨m,c⟩ := mc
    obtain ⟨a,rfl⟩ := singleton_of_length (hp (m,c) (List.Mem.head _))
    simp only [List.foldl_cons, coeffMod2_cons, list1_beq]
    rw [ih _ (fun mc h => hp mc (List.Mem.tail _ h)), inner_mul_foldl, square_inner u a c q hq]
    cases (coeffMod2 [u,u] acc) <;> cases (a == u) <;> cases (intOdd c) <;>
      cases (coeffMod2 [u] p) <;> cases (coeffMod2 [u] q) <;> rfl

private theorem square_product (u : Fin 32) {x y z : Poly}
    (hx : ValidDeg x) (hy : ValidDeg y) (hm : polyMulChecked x y = some z) :
    coeffMod2 [u.val,u.val] z = (lOfPoly x u && lOfPoly y u) ∧
    (z ≠ [] → qOfPoly x = qZero ∧ qOfPoly y = qZero) := by
  cases x with
  | nil =>
    simp [polyMulChecked] at hm
    subst z
    exact ⟨rfl, fun h => False.elim (h rfl)⟩
  | cons mx xs =>
    cases y with
    | nil =>
      simp [polyMulChecked] at hm
      subst z
      exact ⟨by simp [lOfPoly], fun h => False.elim (h rfl)⟩
    | cons my ys =>
      simp only [polyMulChecked, List.isEmpty_cons, Bool.or_self, Bool.false_eq_true, ite_false] at hm
      split at hm
      · contradiction
      · rename_i hdeg
        have gx := maxDeg_ge_mem (p := mx :: xs) (List.Mem.head xs)
        have gy := maxDeg_ge_mem (p := my :: ys) (List.Mem.head ys)
        have lx := (hx mx (List.Mem.head xs)).1
        have ly := (hy my (List.Mem.head ys)).1
        have dx : maxDeg (mx :: xs) ≤ 1 := by omega
        have dy : maxDeg (my :: ys) ≤ 1 := by omega
        have px : ∀ mc ∈ mx :: xs, mc.1.length = 1 := by
          intro mc h
          have := (hx mc h).1
          have := maxDeg_ge_mem h
          omega
        have py : ∀ mc ∈ my :: ys, mc.1.length = 1 := by
          intro mc h
          have := (hy mc h).1
          have := maxDeg_ge_mem h
          omega
        obtain rfl := Option.some.inj hm
        exact ⟨by simpa only [lOfPoly, coeffMod2_nil, false_bxor] using
          square_outer u.val (mx :: xs) (my :: ys) [] px py,
          fun _ => ⟨qOfPoly_eq_zero_of_maxDeg_le_one dx, qOfPoly_eq_zero_of_maxDeg_le_one dy⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem outputs_square_free :
    ∀ (u : Fin 32) (idx : Fin 16),
      coeffMod2 [u.val,u.val] (nthDef [] (expectedMatmulOutputs 4) idx.val) = false := by decide

/-- A pivot with both sources odd at a lost coordinate requires an additional
    read above the rank-loss floor, even if its alternating form is on target. -/
theorem singleton_square_pivot_reads (p : Program) (S : Nat) (u : Fin 32)
    {pre tail : List Inst} {d a b : Nat} {m next f : Mem} {c cn cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c (.mul d a b) = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ k, InSpan linXorMod (pureReads m (.mul d a b :: tail)) (unitVec k))
    (hkill : ∀ x ∈ pureReads next tail, x u = false)
    {x y : Poly} (hx : memGet m a = some x) (hy : memGet m b = some y)
    (hu : lOfPoly x u = true) (hv : lOfPoly y u = true) :
    36 - S ≤ countGt S (allSrcs (.mul d a b :: tail)) + exitReadsAbove S p := by
  apply observed_pivot_suffix_reads p S (fun x => x u) rfl (fun _ _ => rfl)
    ⟨u, by simp [unitVec]⟩ hr hs ht hcol hfull hkill (coeffMod2 [u.val,u.val])
  · intro x y
    exact coeffMod2_polyAddSign _ x y 1 intOdd_one_mul
  · intro x y
    exact coeffMod2_polyAddSign _ x y (-1) intOdd_neg
  · intro idx hi
    exact outputs_square_free u ⟨idx,hi⟩
  · intro x y z hx hy hm kx ky
    obtain ⟨hproduct, hpure⟩ := square_product u hx hy hm
    by_cases hz : z = []
    · simp [hz]
    · rw [hproduct, kx (hpure hz).1]
      rfl
  · rfl
  · have hd := runOps_preserves_validDeg pre hr
        (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
    obtain ⟨x',y',z,hx',hy',hm,rfl⟩ := stepInst_mul_inv hs
    rw [hx, Option.some.injEq] at hx'
    rw [hy, Option.some.injEq] at hy'
    subst x'
    subst y'
    simp only [instDst, memGet_memSet_eq, Option.getD_some]
    rw [(square_product u (hd a x hx) (hd b y hy) hm).1, hu, hv]
    rfl

private theorem span_preserves_zero (u : Fin 32) (xs : List LinVec)
    (hk : ∀ x ∈ xs, x u = false) (mask : Nat) : comb linXorMod xs mask u = false := by
  induction xs generalizing mask with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun y hy => hk y (List.Mem.tail _ hy)) (mask / 2)
    simp only [comb]
    split
    · change bxor (x u) (comb linXorMod xs (mask / 2) u) = false
      rw [hk x (List.Mem.head _), ht]
      rfl
    · exact ht

/-- At the ten-read boundary with a singleton separator, the pivot has
    exactly one source odd in the lost coordinate. -/
theorem singleton_pivot_source_parity (p : Program) (u : Fin 32)
    {pre tail : List Inst} {d a b : Nat} {m next f : Mem} {c cn cf : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c (.mul d a b) = some (next,cn))
    (ht : runOps next cn tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ k, InSpan linXorMod (pureReads m (.mul d a b :: tail)) (unitVec k))
    (hkill : ∀ x ∈ pureReads next tail, x u = false)
    {x y : Poly} (hx : memGet m a = some x) (hy : memGet m b = some y)
    (hreads : countGt 25 (allSrcs (.mul d a b :: tail)) + exitReadsAbove 25 p ≤ 10) :
    bxor (lOfPoly x u) (lOfPoly y u) = true := by
  cases h₁ : lOfPoly x u <;> cases h₂ : lOfPoly y u
  · exfalso
    have killAll : ∀ v ∈ pureReads m (.mul d a b :: tail), v u = false := by
      intro v hv
      rw [pureReads_cons hs] at hv
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨addr,w,ha,hw,_,rfl⟩ := stepPure_iff.mp h
        simp [instSrcs] at ha
        rcases ha with rfl | rfl
        · rw [hx, Option.some.injEq] at hw
          rwa [← hw]
        · rw [hy, Option.some.injEq] at hw
          rwa [← hw]
      · exact hkill v h
    obtain ⟨mask,_,hm⟩ := hfull u
    have hc := span_preserves_zero u _ killAll mask
    rw [hm] at hc
    simp [unitVec] at hc
  · rfl
  · rfl
  · have charge := singleton_square_pivot_reads p 25 u hr hs ht hcol hfull hkill hx hy h₁ h₂
    omega

end Matmul4x4.Proofs.QuadraticEvaluation
