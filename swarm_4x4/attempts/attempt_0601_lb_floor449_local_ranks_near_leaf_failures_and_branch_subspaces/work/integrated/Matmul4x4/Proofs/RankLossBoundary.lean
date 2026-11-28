import Matmul4x4.Proofs.SuffixTrace
import Matmul4x4.Proofs.LoomisWhitney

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
