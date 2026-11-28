import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.PivotObservation

open Spec Algebra Pigeonhole SpaceTime TierDecomp CutwidthM1 LoomisWhitney
open DependencyPaths SuffixTrace RankLossPivots RankLossGates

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
theorem extra_pivot_suffix_read (p : Program) (S : Nat)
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
    (observe : QuadForm → Bool) (oz : observe qZero = false)
    (oa : ∀ x y, observe (qAdd x y) = bxor (observe x) (observe y))
    (oout : ∀ j k : Fin 4, observe (cOut j k) = false)
    (ogate : ∀ x y, dual x = false → dual y = false → observe (wedge x y) = false)
    (oseed : observe (qOfPoly ((memGet next (instDst i)).getD [])) = true) :
    36 - S ≤ countGt S (allSrcs (i :: tail)) + exitReadsAbove S p := by
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz hne
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hout := (collectOutputs_props p.outputs hcol).2.1
  let base := rankLossProjection dual coord
  let pivot := ((memGet next (instDst i)).getD [])
  let proj := cancelSeed base (fun v => observe (qOfPoly v)) (base pivot)
  have same (v : Poly) (h : observe (qOfPoly v) = false) : proj v = base v := by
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
      have hseen : observe (qOfPoly pivot) = true := oseed
      funext k
      change bxor (base v k) (observe (qOfPoly v) && base pivot k) = false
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
        obtain ⟨_,_,hq,hclean⟩ := polyMulChecked_props (hvd s x hx) (hvd t y hy) hprod
        have hobs : observe (qOfPoly z) = false := by
          by_cases h : qOfPoly z = qZero
          · rw [h, oz]
          · obtain ⟨hx',hy'⟩ := hclean h
            rw [hq]
            exact ogate _ _ (killed s x (by simp [instSrcs]) hx hx')
              (killed t y (by simp [instSrcs]) hy hy')
        rw [same z hobs]
        exact product_projects_zero dual coord hz ha hvd hj killed (by simp [memGet_memSet_eq])
      | add | sub | copy => contradiction
  have hcut := certified_suffix_reads p (i :: tail) S 36 proj
    (cancelSeed_add base _ (base pivot) polyAdd (rankLossProjection_add dual coord ha)
      (fun x y => by rw [qOfPoly_polyAdd, oa]))
    (cancelSeed_add base _ (base pivot) polySub (rankLossProjection_sub dual coord ha)
      (fun x y => by rw [qOfPoly_polySub, oa]))
    [] hrpost hout gate witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      apply witnesses_span p hcol dual coord row col hcols _ hfull gs
      · intro u hu
        obtain ⟨before,j,after,mb,cb,a,v,he,hb,ha',hv,hq,rfl⟩ := reads_source hrpost hu
        have h := hreads before j after mb cb a v he hb ha' hv
        rw [same v (by rw [hq,oz])] at h
        have eq : base v = linearPorts (lOfPoly v) := by
          funext k
          by_cases hk : k < 32
          · simp [base, hk, rankLossProjection, linearPorts]
          · simp only [base, rankLossProjection, linearPorts, dite_eq_right hk, hq]
            split
            · exact hz
            · rfl
        rwa [eq] at h
      · intro a ha' v hv
        obtain ⟨idx,hidx,he⟩ := exists_nthDef_of_mem 0 p.outputs ha'
        have hh := (collectOutputs_props p.outputs hcol).2.2 idx hidx
        have hi : idx < 16 := by
          have hlen := (collectOutputs_props p.outputs hcol).1
          rw [expectedMatmulOutputs4_len] at hlen
          omega
        have hm : v = nthDef [] (expectedMatmulOutputs 4) idx := by
          rw [he, hv] at hh
          exact Option.some.inj hh
        have hobs : observe (qOfPoly v) = false := by
          let j : Fin 4 := ⟨idx / 4, by omega⟩
          let k : Fin 4 := ⟨idx % 4, by omega⟩
          have heq : idx = 4*j.val+k.val := by dsimp [j,k]; omega
          rw [hm, heq, qOfPoly_expected]
          exact oout j k
        simpa only [same v hobs] using hfinal a ha' v hv)
  simpa only [List.length_nil, Nat.add_zero] using hcut


end Matmul4x4.Proofs.PivotObservation
