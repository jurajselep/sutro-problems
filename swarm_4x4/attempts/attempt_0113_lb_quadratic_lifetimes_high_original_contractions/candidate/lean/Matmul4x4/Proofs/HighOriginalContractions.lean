import Matmul4x4.Proofs.RankLossResult

namespace Matmul4x4.Proofs.HighOriginalContractions
open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.DependencyPaths

/-- The dual must vanish only on source forms of suffix MUL gates that produce
    nonzero alternating quadratics. COPY, ADD and SUB sources are unrestricted. -/
def KillsProducts (dual : LinVec → Bool) (m : Mem) (c : Nat) (post : List Inst) :=
  ∀ pre rest d s t m₁ m₂ c₁ c₂ w, post = pre ++ .mul d s t :: rest →
    runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ (.mul d s t) = some (m₂,c₂) →
    memGet m₂ d = some w → qOfPoly w ≠ qZero →
    ∀ a ∈ [s,t], ∀ v, memGet m₁ a = some v → dual (lOfPoly v) = false

/-- After an original input has stayed unread through the entire prefix, every
    target's contraction at that input is annihilated by each suffix dual. -/
theorem target_zero (p : Program) (hlen : p.inputs.length = 32) (u : Fin 32)
    (pre post : List Inst) {m f : Mem} {c cf : Nat}
    (hp : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c))
    (hr : runOps m c post = some (f,cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hn : nthDef 0 p.inputs u.val ∉ allSrcs pre)
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (ha : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hk : KillsProducts dual m c post) (idx : Fin 16) :
    dual (iota (cOutIdx idx) u) = false := by
  let proj (w : Poly) (_ : Nat) := dual (iota (qOfPoly w) u)
  have h0 : ∀ a v, memGet (p.inputs.zip (symbolicInputs 4)) a = some v → ValidDeg v :=
    fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1
  have hvd := runOps_preserves_validDeg pre hp h0
  obtain ⟨ho,hw⟩ := noVar_ops1_trace u _ pre hn hp h0 (fun b hb w h => noVar_initMem_ne hlen u hb h)
  have hrow : ∀ a w, memGet m a = some w → iota (qOfPoly w) u = vZero := by
    intro a w h; by_cases he : a = nthDef 0 p.inputs u.val
    · subst a; by_cases hwr : nthDef 0 p.inputs u.val ∈ pre.map instDst
      · exact funext (hw hwr w h).2
      · rw [runOps_not_dst_eq pre hp hwr] at h
        rw [(initMem_validDeg_and_qZero p.inputs _ w h).2]; rfl
    · exact funext (ho a he w h).2
  have hadd : ∀ x y, proj (polyAdd x y) = portSpace.add (proj x) (proj y) := by
    intro x y; funext j; dsimp [proj]; rw [qOfPoly_polyAdd]
    exact ha (iota (qOfPoly x) u) (iota (qOfPoly y) u)
  have hsub : ∀ x y, proj (polySub x y) = portSpace.add (proj x) (proj y) := by
    intro x y; funext j; dsimp [proj]; rw [qOfPoly_polySub]
    exact ha (iota (qOfPoly x) u) (iota (qOfPoly y) u)
  have hscale (v : LinVec) (hv : dual v = false) (b : Bool) : dual (vScale b v) = false := by
    cases b
    · exact hz
    · have he : vScale true v = v := by funext j; simp [vScale]
      rw [he]; exact hv
  have hgate : ∀ front i rest m₁ m₂ c₁ c₂, post = front ++ i :: rest → runOps m c front = some (m₁,c₁) →
      stepInst m₁ c₁ i = some (m₂,c₂) → MulPorts proj [] i m₁ m₂ := by
    intro front i rest m₁ m₂ c₁ c₂ he hfront hs hm w hw
    cases i with
    | copy | add | sub => contradiction
    | mul d s t =>
      obtain ⟨x,y,z,hx,hy,hzmul,rfl⟩ := stepInst_mul_inv hs
      simp only [instDst,memGet_memSet_eq,Option.some.injEq] at hw; subst w
      have hval := runOps_preserves_validDeg front hfront hvd
      have hq := (polyMulChecked_props (hval _ _ hx) (hval _ _ hy) hzmul).2.2.1
      have hnull : dual (iota (qOfPoly z) u) = false := by
        by_cases hqz : qOfPoly z = qZero
        · rw [hqz]; exact hz
        · have hkill := hk front rest d s t _ _ _ _ z he hfront hs (memGet_memSet_eq _ _ _) hqz
          rw [hq,iota_wedge,ha,hscale _ (hkill t (by simp) _ hy),hscale _ (hkill s (by simp) _ hx)]; rfl
      have eq : proj z = portSpace.zero := by funext j; exact hnull
      rw [eq]; exact inSpan_zero portSpace []
  have hf := (replay_ports proj hadd hsub [] [] (fun _ h => h) post p.outputs hr hgate (by
    intro a _ w h
    have eq : proj w = portSpace.zero := by funext j; dsimp [proj]; rw [hrow a w h]; exact hz
    rw [eq]; exact inSpan_zero portSpace [])).1
  obtain ⟨hl,_,hnth⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hl
  have hi : idx.val < p.outputs.length := by rw [hl]; exact idx.isLt
  obtain ⟨mask,_,he⟩ := hf _ (nthDef_mem 0 p.outputs idx.val hi) _ (hnth idx.val hi)
  have hout : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
    have : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
    conv => lhs; rw [this]
    exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
  have h := congrFun he 0
  change false = dual (iota (qOfPoly _) u) at h
  rw [hout] at h
  exact h.symm

/-- The separator built from all later pure reads satisfies the weaker condition
    on nonzero products used by target_zero. -/
theorem killsProducts_of_pureReads {dual : LinVec → Bool} {m : Mem} {c : Nat} {post : List Inst}
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hk : ∀ x ∈ SuffixTrace.pureReads m post, dual x = false) : KillsProducts dual m c post := by
  intro pre rest d s t m₁ m₂ c₁ c₂ w he hp hs hw hn a ha v hv
  obtain ⟨x,y,z,hx,hy,hprod,rfl⟩ := stepInst_mul_inv hs
  simp only [memGet_memSet_eq,Option.some.injEq] at hw; subst w
  have hvd := runOps_preserves_validDeg pre hp hd
  obtain ⟨hqx,hqy⟩ := (polyMulChecked_props (hvd _ _ hx) (hvd _ _ hy) hprod).2.2.2 hn
  have hqv : qOfPoly v = qZero := by
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact Option.some.inj (hx.symm.trans hv) ▸ hqx
    · have h' : a = t := by simpa using h
      subst a; exact Option.some.inj (hy.symm.trans hv) ▸ hqy
  apply hk
  rw [he]
  exact SuffixTrace.read_mem pre rest hp hs ha hv hqv

/-- Every matrix-matching partner of a forbidden original coordinate has a
    unit vector that is also killed by the dual. -/
theorem partner_zero {idx : Fin 16} {u w : Fin 32} {dual : LinVec → Bool}
    (h : dual (iota (cOutIdx idx) u) = false) (hp : isUnitIota idx u w = true) :
    dual (unitVec w) = false := by rwa [iota_eq_unitVec_of_isUnitIota hp] at h

theorem sole_read_nonmul (p : Program) (hv : ValidMatmul4x4 p) (u : Fin 32)
    (h : let a := nthDef 0 p.inputs u.val; let m := p.inputs.zip (symbolicInputs 4);
       traceNonMulQZHits a m p.ops + traceMulQZHits a m p.ops ≤ 1) :
    traceMulQZHits (nthDef 0 p.inputs u.val) (p.inputs.zip (symbolicInputs 4)) p.ops = 0 := by
  obtain ⟨hl,_,_,f,cf,hr,hc⟩ := unpack_valid p hv
  have hfour := input_4read_amplification p hl hr hc u
  dsimp only at h
  omega

private theorem pure_append (pre post : List Inst) {start mid : Mem} {c d : Nat}
    (hr : runOps start c pre = some (mid,d)) :
    SuffixTrace.pureReads start (pre ++ post) = SuffixTrace.pureReads start pre ++ SuffixTrace.pureReads mid post := by
  induction pre generalizing start c with
  | nil => simp only [runOps,Option.some.injEq,Prod.mk.injEq] at hr; exact hr.1 ▸ rfl
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst start c i with
    | none => rw [hs] at hr; cases hr
    | some mc =>
      obtain ⟨n,e⟩ := mc; rw [hs] at hr
      rw [List.cons_append,SuffixTrace.pureReads_cons hs,SuffixTrace.pureReads_cons hs,ih hr,List.append_assoc]

/-- Unlike a dual that only annihilates products, a dual killing *all* pure
    suffix reads must vanish also on the original high input itself. -/
theorem original_zero_of_pureReads (p : Program) (hv : ValidMatmul4x4 p) (u : Fin 32)
    (pre post : List Inst) (hsp : p.ops = pre ++ post) {m : Mem} {c : Nat}
    (hp : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c))
    (hn : nthDef 0 p.inputs u.val ∉ allSrcs pre) (dual : LinVec → Bool)
    (hk : ∀ x ∈ SuffixTrace.pureReads m post, dual x = false) : dual (unitVec u) = false := by
  obtain ⟨hlen,_,_,_,_,_,_⟩ := unpack_valid p hv
  have h := RankLossBoundary.full_trace p hv u
  rw [hsp,pure_append pre post hp] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨front,i,rest,n,d,a,v,he,hr,hs,hmem,_,hl⟩ := SuffixTrace.reads_source hp h
    rw [he,allSrcs_append] at hn
    simp only [allSrcs,List.mem_append,not_or] at hn
    have hvd := fun a w hw => (initMem_validDeg_and_qZero p.inputs a w hw).1
    have hno := (noVar_ops1_trace u _ front hn.1 hr hvd (fun b hb w hw => noVar_initMem_ne hlen u hb hw)).1
    have hf := (hno a (fun e => hn.2.1 (e ▸ hs)) v hmem).1
    rw [hl] at hf; simp [unitVec] at hf
  · exact hk _ h

#print axioms target_zero
#print axioms original_zero_of_pureReads
end Matmul4x4.Proofs.HighOriginalContractions
