import Matmul4x4.Proofs.ProductTagSpectrum
import Matmul4x4.Proofs.PairedReadChannels

namespace Matmul4x4.Proofs.TaggedReadCut

open Matmul4x4.Spec Algebra LoomisWhitney Pigeonhole TierDecomp
open SpaceTime CutwidthM1 SuffixTrace ProductTagSpectrum PairedReadChannels

/-- The 32-dimensional invertible character charges both sides of the cut. -/
theorem split_character_weight (before after : List (LinVec × LinVec))
    {a b : Fin 4 → Fin 4 → Bool}
    (ab : ∀ i j, matMul4 a b i j = idMat4 i j)
    (ba : ∀ i j, matMul4 b a i j = idMat4 i j)
    (h : ∀ u v, omegaMat4 a u v =
      (characterForm after u v ^^ characterForm before u v)) :
    16 ≤ before.length + after.length := by
  have hsum : omegaMat4 a = qAdd (characterForm after) (characterForm before) := by
    funext u v
    rw [h]
    unfold qAdd
    cases characterForm after u v <;> cases characterForm before u v <;> rfl
  obtain ⟨gs, hlen, hs⟩ := imDimLe_add (character_dimension after) (character_dimension before)
  rw [← hsum] at hs
  have hrank := invertible_mat4_imDim_32 ab ba gs hs
  omega


open DependencyPaths FourUse RankLossPivots RankLossGates

private theorem prefix_ports (project : Poly → Port)
    (hadd : ∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y))
    (hsub : ∀ x y, project (polySub x y) = portSpace.add (project x) (project y))
    (ops : List Inst) {m f : Mem} {c cf : Nat}
    (hr : runOps m c ops = some (f,cf)) (initial : List Port)
    (hstart : ∀ a v, memGet m a = some v → InSpan portSpace initial (project v)) :
    ∃ gs : List Port, gs.length ≤ initial.length + (ops.filter isMulInst).length ∧
      ∀ a v, memGet f a = some v → InSpan portSpace gs (project v) := by
  induction ops generalizing m c initial with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, _⟩ := hr
    exact ⟨initial, by simp, hstart⟩
  | cons i rest ih =>
    cases hs : stepInst m c i with
    | none => simp [runOps, hs] at hr
    | some state =>
      obtain ⟨next,cn⟩ := state
      simp only [runOps, hs] at hr
      let seeds := if isMulInst i then [project ((memGet next (instDst i)).getD [])] else []
      let available := initial ++ seeds
      have hgate : MulPorts project seeds i m next := by
        intro hm v hv
        apply inSpan_mem portSpace _
        simp [seeds, hm, hv]
      have hcover : ∀ a v, memGet next a = some v → InSpan portSpace available (project v) := by
        have old : ∀ a v, memGet m a = some v → InSpan portSpace available (project v) :=
          fun a v h => inSpan_mono portSpace initial
            (fun _ hm => inSpan_mem portSpace _ (List.mem_append_left _ hm)) (hstart a v h)
        intro a v hv
        by_cases eq : a = instDst i
        · subst a
          exact gate_with_sources project hadd hsub
            (fun _ h => List.mem_append_right _ h) hs hgate (fun a v _ => old a v) v hv
        · exact old a v ((stepInst_other_eq hs eq) ▸ hv)
      obtain ⟨gs, hl, hw⟩ := ih hr available hcover
      refine ⟨gs, ?_, hw⟩
      simp only [available, List.length_append] at hl
      cases hm : isMulInst i <;> simp [seeds, hm] at hl ⊢ <;> omega

/-- At the same cut as the tagged expansion, at least four products have
    already been executed when the critical instruction finishes. -/
theorem four_products_at_cut {p : Program} (hv : ValidMatmul4x4 p)
    {pre : List Inst} {head : Inst} {tail : List Inst} {m next : Mem} {c c' : Nat}
    (hops : p.ops = pre ++ head :: tail)
    (hpre : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c))
    (hstep : stepInst m c head = some (next,c'))
    (hloss : ∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) :
    4 ≤ ((pre ++ [head]).filter isMulInst).length := by
  obtain ⟨_, _, _, f, cf, hr, hcollect⟩ := unpack_valid p hv
  obtain ⟨u, hu⟩ := hloss
  obtain ⟨dual, hz, hadd, hkill, hunit⟩ := SuffixSeparator.separate_unit _ u hu
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz ⟨u,hunit⟩
  let project : Poly → Port := fun v j => rankLossProjection dual coord v (32+j)
  have add (x y : Poly) : project (polyAdd x y) = portSpace.add (project x) (project y) := by
    funext j
    exact congrFun (rankLossProjection_add dual coord hadd x y) (32+j)
  have sub (x y : Poly) : project (polySub x y) = portSpace.add (project x) (project y) := by
    funext j
    exact congrFun (rankLossProjection_sub dual coord hadd x y) (32+j)
  rw [hops] at hr
  obtain ⟨m',c₁,hpre',hpost⟩ := runOps_append pre (head :: tail) hr
  rw [hpre] at hpre'
  simp only [Option.some.injEq, Prod.mk.injEq] at hpre'
  obtain ⟨rfl,rfl⟩ := hpre'
  have hrhead : runOps (p.inputs.zip (symbolicInputs 4)) 0 (pre ++ [head]) = some (next,c') := by
    have append_step : ∀ (pref : List Inst) (start : Mem) (cost : Nat),
        runOps start cost pref = some (m,c) →
        runOps start cost (pref ++ [head]) = some (next,c') := by
      intro pref
      induction pref with
      | nil =>
        intro start cost he
        simp only [runOps, Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl,rfl⟩ := he
        simp [runOps,hstep]
      | cons i rest ih =>
        intro start cost he
        simp only [runOps] at he
        split at he
        · rename_i a b hs
          simpa only [List.cons_append, runOps, hs] using ih a b he
        · contradiction
    exact append_step pre _ _ hpre
  obtain ⟨gs, hlen, hstart⟩ := prefix_ports project add sub _ hrhead [] (by
      intro a v hv'
      have hz' := (initMem_validDeg_and_qZero p.inputs a v hv').2
      have he : project v = portSpace.zero := by
        funext j
        have hj : ¬ 32 + j < 32 := by omega
        have hz'' : ∀ k, iota qZero k = vZero := by intro k; rfl
        simp [project, rankLossProjection, hj, hz', hz'', hz, portSpace]
      rw [he]
      exact inSpan_zero portSpace _)
  have hdeg := runOps_preserves_validDeg (pre ++ [head]) hrhead
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have htail : runOps next c' tail = some (f,cf) := by simpa only [runOps,hstep] using hpost
  have hg : ∀ pref i rest m₁ m₂ c₁ c₂, tail = pref ++ i :: rest →
      runOps next c' pref = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
      MulPorts project [] i m₁ m₂ := by
    intro pref i rest m₁ m₂ c₁ c₂ ht hp hs hm v hv'
    cases i with
    | mul d s t =>
      have hzero := product_projects_zero dual coord hz hadd
        (runOps_preserves_validDeg pref hp hdeg) hs
        (fun a w ha hw hq => hkill _ (ht ▸ SuffixTrace.read_mem pref rest hp hs ha hw hq)) hv'
      have he : project v = portSpace.zero := by
        funext j
        exact congrFun hzero (32+j)
      rw [he]
      exact inSpan_zero portSpace _
    | add | sub | copy => contradiction
  obtain ⟨hfinal,_⟩ := replay_ports project add sub [] gs (by simp) tail p.outputs htail hg
    (fun a _ v hv' => hstart a v hv')
  let idx (t : Fin 4) := 4 * (row t).val + (col t).val
  let out (t : Fin 4) := project (nthDef [] (expectedMatmulOutputs 4) (idx t))
  let units := (finList 4).map out
  have hspan : ∀ v ∈ units, InSpan portSpace gs v := by
    intro v hv'
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hv'
    obtain ⟨hl, _, hget⟩ := collectOutputs_props p.outputs hcollect
    rw [expectedMatmulOutputs4_len] at hl
    have ht : idx t < p.outputs.length := by
      change 4 * (row t).val + (col t).val < p.outputs.length
      omega
    exact hfinal _ (nthDef_mem 0 p.outputs (idx t) ht) _ (hget _ ht)
  have hdim := pivots_le_length portSpace gs units (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) (by
      intro i j hi hj
      have hi' : i < 4 := by simpa [units, length_finList] using hi
      have hj' : j < 4 := by simpa [units, length_finList] using hj
      rw [show nthDef portSpace.zero units i = out ⟨i,hi'⟩ from
        nthDef_finList_map portSpace.zero out ⟨i,hi'⟩]
      have hj'' : ¬ 32 + j < 32 := by omega
      simp [out, idx, project, rankLossProjection, hj'', hj', qOfPoly_expected, hcols]
      rfl) hspan
  simp [units, length_finList] at hdim
  simp only [List.length_nil, Nat.zero_add] at hlen
  exact Nat.le_trans hdim hlen

/-- At the rank-loss cut the suffix's tagged products and backward demand
    recover each output character using the same cut memory counted by the
    paired-read bound. The prefix products are selected by the suffix demand. -/
theorem character_at_paired_cut (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre head tail m c next c' before after,
      p.ops = pre ++ head :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c head = some (next,c') ∧
      TraceMatches pre before ∧ TraceMatches (head :: tail) after ∧
      (∀ u, InSpan linXorMod (pureReads m (head :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      4 ≤ ((pre ++ [head]).filter isMulInst).length ∧
      (∀ S, 35 + pairedCount S m (head :: tail) + countGt S (allSrcs pre) ≤
        S + opsReadsAbove S p + exitReadsAbove S p) ∧
      ∀ a u v,
        let targets := characterTargets p.outputs a
        let cutTargets := demandBefore (after.map ProductRoute.routeOnly) targets
        omegaMat4 a u v =
          (characterForm (selectedProducts after targets) u v ^^
            characterForm (selectedProducts before cutTargets) u v) := by
  obtain ⟨pre, head, tail, m, c, next, c', hops, hpre, hstep, hfull, hloss, hcost⟩ :=
    rank_loss_paired_reads p hv
  obtain ⟨_, _, _, final, cost, hrun, hcollect⟩ := unpack_valid p hv
  rw [hops] at hrun
  obtain ⟨m', c'', hpre', hpost⟩ := runOps_append pre (head :: tail) hrun
  rw [hpre] at hpre'
  simp only [Option.some.injEq, Prod.mk.injEq] at hpre'
  obtain ⟨rfl, rfl⟩ := hpre'
  have hdeg := runOps_preserves_validDeg pre hpre
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  obtain ⟨before, hbefore, replayBefore⟩ := trace_routes
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1) hpre
  obtain ⟨after, hafter, replayAfter⟩ := trace_routes hdeg hpost
  refine ⟨pre, head, tail, m, c, next, c', before, after, hops, hpre, hstep,
    hbefore, hafter, hfull, hloss, four_products_at_cut hv hops hpre hstep hloss, hcost, ?_⟩
  intro a u v
  let targets := characterTargets p.outputs a
  let cutTargets := demandBefore (after.map ProductRoute.routeOnly) targets
  have hb := routed_character before cutTargets
    (readQuadratic (p.inputs.zip (symbolicInputs 4)) u v) u v
  rw [replayBefore u v, initial_quadratic_zero p u v, parity_constant_false, Bool.xor_false] at hb
  have ha := routed_character after targets (readQuadratic m u v) u v
  rw [replayAfter u v] at ha
  change parity (readQuadratic final u v) (characterTargets p.outputs a) =
    (characterForm (selectedProducts after targets) u v ^^ parity (readQuadratic m u v) cutTargets) at ha
  rwa [final_character p.outputs a final u v (fun k => final_output_quadratic hcollect k u v), hb] at ha

end Matmul4x4.Proofs.TaggedReadCut
