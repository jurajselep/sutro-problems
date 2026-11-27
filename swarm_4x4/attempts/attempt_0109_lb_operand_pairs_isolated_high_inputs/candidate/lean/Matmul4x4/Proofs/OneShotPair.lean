import Matmul4x4.Proofs.CutwidthM1

namespace Matmul4x4.Proofs.OneShotPair
open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.CutwidthM1

private def chosenOut (u : Fin 32) : Fin 16 :=
  ⟨if u.val < 16 then 4 * (u.val / 4) else (u.val - 16) % 4, by split <;> omega⟩
private def partner (u : Fin 32) : Fin 32 :=
  ⟨if u.val < 16 then 16 + 4 * (u.val % 4) else (u.val-16) / 4, by split <;> omega⟩
private theorem matchingCheck : (finList 32).all (fun u => (finList 32).all (fun v =>
  (u == v) || (cOutIdx (chosenOut u) u (partner u) != cOutIdx (chosenOut u) v (partner u)))) = true := by decide
private theorem matching (u v : Fin 32) (hne : u ≠ v) :
    cOutIdx (chosenOut u) u (partner u) ≠ cOutIdx (chosenOut u) v (partner u) := by
  have h := forall_fin_of_all _ (forall_fin_of_all _ matchingCheck u) v
  simpa [hne] using h

private def Agree (u v : Fin 32) (p : Poly) :=
  lOfPoly p u = lOfPoly p v ∧ ∀ x, qOfPoly p u x = qOfPoly p v x

private theorem step_good {u v : Fin 32} {m n : Mem} {c d : Nat} {i : Inst}
    (hs : stepInst m c i = some (n,d)) (hdeg : ∀ a p, memGet m a = some p → ValidDeg p)
    (hsr : ∀ s ∈ instSrcs i, ∀ p, memGet m s = some p → Agree u v p) :
    ∀ p, memGet n (instDst i) = some p → Agree u v p := by
  cases i with
  | copy dst s =>
    obtain ⟨p,hp,rfl⟩ := stepInst_copy_inv hs
    intro w hw; simp only [instDst, memGet_memSet_eq,Option.some.injEq] at hw
    subst w; exact hsr s (by simp [instSrcs]) p hp
  | add dst s t | sub dst s t =>
    obtain ⟨p,q,hp,hq,rfl⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
    obtain ⟨pl,pq⟩ := hsr s (by simp [instSrcs]) p hp
    obtain ⟨ql,qq⟩ := hsr t (by simp [instSrcs]) q hq
    intro w hw; simp only [instDst, memGet_memSet_eq,Option.some.injEq] at hw
    subst w; constructor
    · simp only [lOfPoly_polyAdd,lOfPoly_polySub,vAdd,pl,ql]
    · intro x; simp only [qOfPoly_polyAdd,qOfPoly_polySub,qAdd,pq x,qq x]
  | mul dst s t =>
    obtain ⟨p,q,w,hp,hq,hw,rfl⟩ := stepInst_mul_inv hs
    obtain ⟨_,hl,hquad,_⟩ := polyMulChecked_props (hdeg s p hp) (hdeg t q hq) hw
    have pl := (hsr s (by simp [instSrcs]) p hp).1
    have ql := (hsr t (by simp [instSrcs]) q hq).1
    intro z hz; simp only [instDst, memGet_memSet_eq,Option.some.injEq] at hz
    subst z; exact ⟨by rw [hl]; rfl, fun x => by simp only [hquad,wedge,pl,ql]⟩

private theorem outside_run (u v : Fin 32) (a b : Nat) (ops : List Inst) {m f : Mem} {c d : Nat}
    (hr : runOps m c ops = some (f,d)) (hna : a ∉ allSrcs ops) (hnb : b ∉ allSrcs ops)
    (hd : ∀ s p, memGet m s = some p → ValidDeg p)
    (h : ∀ s, s ≠ a → s ≠ b → ∀ p, memGet m s = some p → Agree u v p) :
    ∀ s, s ≠ a → s ≠ b → ∀ p, memGet f s = some p → Agree u v p := by
  induction ops generalizing m c with
  | nil => simp only [runOps,Option.some.injEq,Prod.mk.injEq] at hr; exact hr.1 ▸ h
  | cons i ops ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => rw [hs] at hr; cases hr
    | some mc =>
      obtain ⟨n,k⟩ := mc; rw [hs] at hr
      simp only [allSrcs,List.mem_append,not_or] at hna hnb
      apply ih hr hna.2 hnb.2 (stepInst_preserves_validDeg hd hs)
      intro s sa sb p hp
      by_cases he : s = instDst i
      · apply step_good hs hd _ p (he ▸ hp)
        intro r hsrc; exact h r (fun e => hna.1 (e ▸ hsrc)) (fun e => hnb.1 (e ▸ hsrc))
      · rw [stepInst_other_eq hs he] at hp; exact h s sa sb p hp

private theorem right_input (p : Program) (u : Fin 32) (pre tail : List Inst) {m f : Mem} {c d : Nat}
    (hlen : p.inputs.length = 32) (hnd : NoDup p.inputs)
    (hr : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c))
    (ht : runOps m c tail = some (f,d))
    (hcol : collectOutputs f d p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hn : nthDef 0 p.inputs u.val ∉ allSrcs pre) :
    ∃ w, memGet m (nthDef 0 p.inputs u.val) = some w ∧ isQZero w ∧ lOfPoly w = unitVec u := by
  have hiso := unread_isolation_at_tau p pre tail hlen hr ht hcol (u := u)
    (mem_filter_of _ (mem_finList u) (decide_eq_true hn))
  have hlen2 : p.inputs.length = (symbolicInputs 4).length := by rw [hlen]; rfl
  have hu : u.val < p.inputs.length := by rw [hlen]; exact u.isLt
  obtain ⟨w,hw⟩ := memGet_zip_of_mem_keys (vs := symbolicInputs 4) hlen2 (nthDef_mem 0 p.inputs u.val hu)
  obtain ⟨j,hj,haddr,hval⟩ := memGet_zip_index hlen2 hw
  have hj' := nthDef_inj_of_noDup 0 p.inputs hnd j u.val hj hu haddr; subst j
  refine ⟨w,?_,(initMem_validDeg_and_qZero p.inputs _ w hw).2,?_⟩
  · rw [runOps_not_dst_eq pre hr hiso.1]; exact hw
  · funext x; rw [← hval,lOfPoly_symbolicInputs4 u.isLt x]
    change (u.val == x.val) = (x.val == u.val); exact BEq.comm

/-- Distinct original inputs cannot make their sole two reads at one ADD/SUB.
    Source occurrences include the final output reads. -/
theorem cannot_share (p : Program) (hv : ValidMatmul4x4 p) (u v : Fin 32) (hne : u ≠ v)
    (pre post : List Inst) (i : Inst) (dst : Nat)
    (hsp : p.ops = pre ++ i :: post)
    (hi : i = .add dst (nthDef 0 p.inputs u.val) (nthDef 0 p.inputs v.val) ∨
          i = .sub dst (nthDef 0 p.inputs u.val) (nthDef 0 p.inputs v.val))
    (hsrc : ∀ t ∈ [u,v], nthDef 0 p.inputs t.val ∉ allSrcs pre ∧
          nthDef 0 p.inputs t.val ∉ allSrcs post ∧ nthDef 0 p.inputs t.val ∉ p.outputs) : False := by
  obtain ⟨hlen,_,hnd,f,d,hr,hcol⟩ := unpack_valid p hv
  rw [hsp] at hr
  obtain ⟨m,c,hpre,ht⟩ := runOps_append pre (i :: post) hr
  have ha := hsrc u (by simp)
  have hb := hsrc v (by simp)
  obtain ⟨x,hx,hqx,hlx⟩ := right_input p u pre (i :: post) hlen hnd hpre ht hcol ha.1
  obtain ⟨y,hy,hqy,hly⟩ := right_input p v pre (i :: post) hlen hnd hpre ht hcol hb.1
  have hd0 := fun a w hm => (initMem_validDeg_and_qZero p.inputs a w hm).1
  have hd := runOps_preserves_validDeg pre hpre hd0
  have hbefore := outside_run u v _ _ pre hpre ha.1 hb.1 hd0 (by
    intro s hsa hsb w hw
    have hx := noVar_initMem_ne hlen u hsa hw; have hy := noVar_initMem_ne hlen v hsb hw
    exact ⟨hx.1.trans hy.1.symm, fun j => (hx.2 j).trans (hy.2 j).symm⟩)
  unfold runOps at ht
  cases hs : stepInst m c i with
  | none => rw [hs] at ht; cases ht
  | some mc =>
    obtain ⟨n,e⟩ := mc; rw [hs] at ht
    have hdst : ∀ w, memGet n (instDst i) = some w → Agree u v w := by
      rcases hi with rfl | rfl
      all_goals
        obtain ⟨x',y',hx',hy',rfl⟩ := by first | exact stepInst_add_inv hs | exact stepInst_sub_inv hs
        have ex : x' = x := Option.some.inj (hx'.symm.trans hx)
        have ey : y' = y := Option.some.inj (hy'.symm.trans hy)
        subst x'; subst y'
        intro w hw; simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hw; subst w
        refine ⟨?_,?_⟩
        · simp [lOfPoly_polyAdd,lOfPoly_polySub,hlx,hly,vAdd,unitVec,beq_false_of_ne hne,beq_false_of_ne (Ne.symm hne),bxor]
        · intro j; change qOfPoly x = qZero at hqx; change qOfPoly y = qZero at hqy
          simp only [qOfPoly_polyAdd,qOfPoly_polySub,hqx,hqy,qZero,qAdd]
    have hfin := outside_run u v _ _ post ht ha.2.1 hb.2.1 (stepInst_preserves_validDeg hd hs) (by
      intro s hsa hsb w hw; by_cases he : s = instDst i
      · exact hdst w (he ▸ hw)
      · rw [stepInst_other_eq hs he] at hw; exact hbefore s hsa hsb w hw)
    let idx := chosenOut u
    obtain ⟨hl,_,hnth⟩ := collectOutputs_props p.outputs hcol
    rw [expectedMatmulOutputs4_len] at hl
    have hidx : idx.val < p.outputs.length := by rw [hl]; exact idx.isLt
    have ho := nthDef_mem 0 p.outputs idx.val hidx
    have hgood := hfin _ (fun e => ha.2.2 (e ▸ ho)) (fun e => hb.2.2 (e ▸ ho)) _ (hnth idx.val hidx)
    have hout : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [this]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    apply matching u v hne
    simpa only [hout] using hgood.2 (partner u)
#print axioms cannot_share
end Matmul4x4.Proofs.OneShotPair
