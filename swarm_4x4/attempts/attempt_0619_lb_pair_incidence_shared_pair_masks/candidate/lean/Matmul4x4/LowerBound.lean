import Matmul4x4.Proofs.FiveOccupancyParity
import Matmul4x4.Proofs.SaturatedLeafCoverage
import Matmul4x4.Proofs.CutMatching
import Matmul4x4.Proofs.UnopenedMatching
import Matmul4x4.Proofs.QuadraticEvaluation
import Matmul4x4.Proofs.OneFiberSpan
import Matmul4x4.Proofs.SharedImageComponents
import Matmul4x4.Proofs.FiniteEventResidency
import Matmul4x4.Proofs.JointOperandWindows
import Matmul4x4.Proofs.ResidualDual
import Matmul4x4.Proofs.Cap448Physical
import Matmul4x4.Proofs.MixedSupplyRows
import Matmul4x4.Proofs.HeadEviction
import Matmul4x4.Proofs.SlicedFinalCuts
import Matmul4x4.Proofs.TwoMajorEndpointCut
import Matmul4x4.Proofs.LeafPairTable
import Matmul4x4.Proofs.FiveFamilyGraph
import Matmul4x4.Proofs.FiveFamilyCuts
import Matmul4x4.Proofs.LeafEndpointProfile
import Matmul4x4.Proofs.PhysicalFrontierCuts
import Matmul4x4.Proofs.DistinctNearLeaves

namespace Matmul4x4.LowerBound
open Classical Matmul4x4.Spec Matmul4x4.Proofs TierDecomp

def bestLBScore : Nat := 449

/-- Any read above 25 beyond the ten already reserved by the rank-loss
bound increases the five-family lower bound by one. -/
theorem cost_with_high_reads (p : Program) (hv : ValidMatmul4x4 p) :
    448 + opsReadsAbove 25 p + exitReadsAbove 25 p ≤ p.cost + 10 := by
  apply Classical.byContradiction
  intro tooSmall
  have small : p.cost + 10 ≤ 447 + opsReadsAbove 25 p + exitReadsAbove 25 p := by omega
  obtain ⟨rs,ks,c,nd,he,cover,used,hc,family⟩ := FiveFamilyGraph.program_graph p hv small
  obtain ⟨total,frequent,visibility,failures,tight,leaves⟩ :=
    ContractedEndpointBudget.leaf_profile rs ks nd he cover used c hc
  have masks := PhysicalFrontierCuts.physical_cuts rs ks nd he cover used
  dsimp only at masks
  rw [←PhysicalFrontierCuts.same_high rs ks nd,←PhysicalFrontierCuts.same_near rs ks nd] at masks
  apply FiveFamilyCuts.impossible _ _ _ _ _ _ _ _ _ family
  refine ⟨total, frequent, visibility, failures, fun eq => (tight eq).2, leaves,
    masks.1, masks.2.1, ?_⟩
  intro four empty zero
  rcases masks.2.2 four with a | b
  · apply Or.inl
    rw [empty,Nat.mul_zero] at failures
    omega
  · exact Or.inr (b zero empty)

theorem cost_449_of_extra_read (p : Program) (hv : ValidMatmul4x4 p)
    (extra : 11 ≤ opsReadsAbove 25 p + exitReadsAbove 25 p) : 449 ≤ p.cost := by
  have weighted := cost_with_high_reads p hv
  omega

/-- Every valid program exceeds the four reduced cost-448 profiles. -/
theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) : p.cost ≥ bestLBScore :=
  FourMaskOutcome.cost_ge_449_of_last FiveOccupancyParity.no_five p hv

/-- The high-read budget is tight on every trace that reaches the certified floor. -/
theorem high_reads_at_floor (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 448) :
    opsReadsAbove 25 p + exitReadsAbove 25 p = 10 := by
  have floor := RankLossResult.rank_loss_reads p hv 25
  have weighted := cost_with_high_reads p hv
  omega

/-- The four surviving endpoint profiles each exhaust the budget above address 16. -/
theorem intermediate_reads_at_floor (p : Program) (hv : ValidMatmul4x4 p)
    (cap : p.cost ≤ 448) : opsReadsAbove 16 p + exitReadsAbove 16 p = 20 := by
  obtain ⟨rs, ks, c, _, _, _, _, _, _, profiles, supply⟩ :=
    Cap448Physical.physical_profiles p hv cap
  have pairs : c = 0 ∧ ((rs.length = 37 ∧ ks.length = 48) ∨
      (rs.length = 38 ∧ ks.length = 46)) := by
    simp only [Cap448Physical.joinedProfiles, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at profiles
    rcases profiles with h | h | h | h
    · exact ⟨h.2.1, Or.inl ⟨h.1,h.2.2.1⟩⟩
    · exact ⟨h.2.1, Or.inr ⟨h.1,h.2.2.1⟩⟩
    · exact ⟨h.2.1, Or.inr ⟨h.1,h.2.2.1⟩⟩
    · exact ⟨h.2.1, Or.inr ⟨h.1,h.2.2.1⟩⟩
  have upper := (supply pairs.1 pairs.2).1
  obtain ⟨hin, _, hnd, f, cf, run, col⟩ := unpack_valid p hv
  have lower := CutwidthM1.cutwidth_tier16_ge_20 p hin hnd run col
  omega

open Algebra Pigeonhole CharacterRows CharacterIntersection TaggedAdjacency SharedImageLeaf

/-- A character whose selected adjacency image can be coded in 32 bits. -/
def HasImageCode (rs : List Row) (ks : List LinVec) (f : Fin 16) : Prop :=
  let as := active rs f ks
  let A := adjacency as f rs
  ∃ code : Cube as.length → Cube 32,
    ∀ a b, code (act A a) = code (act A b) → act A a = act A b

/-- The graph in the cap-448 census is the same ordered exact product list
to which the shared image exclusion applies. -/
theorem cap448_image_obstruction (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rs = omegaMat4 (f16Mat f)) ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈
          Cap448Physical.joinedProfiles ∧
      ∃ f : Fin 16, 0 < f.val ∧ ¬ HasImageCode rs ks f := by
  obtain ⟨rs, ks, c, tagOrder, nd, expansion, cover, used, _, profiles, _⟩ :=
    Cap448Physical.physical_profiles p hv cap
  refine ⟨rs, ks, c, tagOrder, expansion, profiles, ?_⟩
  apply Classical.byContradiction
  intro impossible
  have codes (f : Fin 16) (hf : 0 < f.val) : HasImageCode rs ks f := by
    apply Classical.byContradiction
    intro missing
    exact impossible ⟨f,hf,missing⟩
  apply SharedImageComponents.exclude_rank32_profiles rs ks nd expansion cover used codes
  simp only [Cap448Physical.joinedProfiles, List.mem_cons, List.not_mem_nil, or_false] at profiles
  rcases profiles with h | h | h | h
  · exact Or.inr (Or.inl ⟨congrArg Prod.fst h, congrArg (fun q => q.2.2.1) h⟩)
  all_goals exact Or.inr (Or.inr (Or.inl
    ⟨congrArg Prod.fst h, Or.inl (congrArg (fun q => q.2.2.1) h)⟩))

private theorem physical_occurrence_count (rs : List Row) (x : LinVec) :
    ((rs.map (fun r => (r.u,r.v))).filter
      (fun w : LinVec × LinVec => decide (w.1=x ∨ w.2=x))).length ≤
      AllLeafFailures.degree rs x := by
  classical
  induction rs with
  | nil => simp [AllLeafFailures.degree]
  | cons r rs ih =>
    change (((r.u,r.v) :: rs.map (fun r => (r.u,r.v))).filter
      (fun w : LinVec × LinVec => decide (w.1=x ∨ w.2=x))).length ≤
        ((if r.u=x then 1 else 0)+(if r.v=x then 1 else 0)) + AllLeafFailures.degree rs x
    by_cases hu : r.u=x <;> by_cases hv : r.v=x <;> simp [hu,hv] at * <;> omega

/-- The exact products of a valid program cannot have the frontier counts
39 products, 46 physical directions and at least two frequent directions. -/
theorem exclude_39_products_46_directions (p : Program) (hv : ValidMatmul4x4 p)
    (freq : List LinVec) (nf : freq.Nodup) (two : 2 ≤ freq.length) :
    let ws := FourUse.collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs
    ws.length=39 → SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd=46 →
    (∀ x∈freq, 4≤(ws.filter
      (fun w : LinVec × LinVec => decide (w.1=x ∨ w.2=x))).length) → False := by
  classical
  intro ws hp hd frequent
  obtain ⟨rs,eq,he,_⟩ := AllLeafFailures.program_double_count p hv
  change rs.map (fun r => (r.u,r.v))=ws at eq
  obtain ⟨ks,nd,hlen,cover,used⟩ := SaturatedLeafRows.exact_cover rs Row.u Row.v
  have len : rs.length=39 := by rw [←eq,List.length_map] at hp; exact hp
  have dirs : ks.length=46 := by
    rw [hlen,←SaturatedLeafRows.distinct_map_pairs,eq,hd]
  have positive (x) (hx : x∈ks) : 0<ContractedEndpointBudget.degree rs x := by
    obtain ⟨r,hr,side⟩ := used x hx
    have tag := (ContractedEndpointBudget.tag_iff rs x r.tag).mpr ⟨r,hr,rfl,side⟩
    exact List.length_pos_of_mem tag
  have count : freq.length≤ContractedEndpointBudget.C rs ks := by
    apply nf.length_le_of_subset
    intro x hx
    have known := frequent x hx
    rw [←eq] at known
    have endpoint := Nat.le_trans known (physical_occurrence_count rs x)
    obtain ⟨w,hm⟩ := List.exists_mem_of_ne_nil
      (l := (rs.map (fun r => (r.u,r.v))).filter
        (fun w : LinVec × LinVec => decide (w.1=x ∨ w.2=x)))
      (by intro e; rw [e] at known; contradiction)
    obtain ⟨hm,yes⟩ := List.mem_filter.mp hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    have mem : x∈ks := (of_decide_eq_true yes).elim
      (fun h => h ▸ (cover r hr).1) (fun h => h ▸ (cover r hr).2)
    apply List.mem_filter.mpr
    exact ⟨mem,decide_eq_true (by rwa [ContractedEndpointBudget.degree_eq])⟩
  exact DistinctNearLeaves.exclude_39_46 rs ks nd he cover positive len dirs (by omega)

open FourUse CutwidthM1 SuffixTrace

/-- A cap-448 trace has a multiplication pivot, with at most one
above-16 source read before its last full pure-read suffix. At a
singleton separator the pivot sources have opposite parity and the
prefix contains three essential products touching that coordinate. -/
theorem cap448_pivot_cut (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 448) :
    ∃ pre tail m c next c' d a b,
      p.ops = pre ++ .mul d a b :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c (.mul d a b) = some (next,c') ∧
      (∀ u, InSpan linXorMod (pureReads m (.mul d a b :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      (liveTau (.mul d a b :: tail) p.outputs).length = 35 ∧
      countGt 25 (allSrcs pre) = 0 ∧ countGt 16 (allSrcs pre) ≤ 1 ∧
      ∀ (u : Fin 32) (x y : Poly), memGet m a = some x → memGet m b = some y →
        (∀ v ∈ pureReads next tail, v u = false) →
        bxor (lOfPoly x u) (lOfPoly y u) = true ∧
        ∃ front, collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs =
          front ++ collectEssMulWedgesExact m (.mul d a b :: tail) p.outputs ∧
          3 ≤ (front.filter (hasU u)).length := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,hmiss,width⟩ :=
    RankLossResult.rank_loss_live_with_pivot p hv
  have suffix : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  obtain ⟨_,_,_,f',cf',run,hcol⟩ := unpack_valid p hv
  rw [hp] at run
  obtain ⟨mid,k,hpre,hpost⟩ := LoomisWhitney.runOps_append pre (i :: tail) run
  rw [hr, Option.some.injEq, Prod.mk.injEq] at hpre
  obtain ⟨rfl,rfl⟩ := hpre
  rw [suffix, Option.some.injEq, Prod.mk.injEq] at hpost
  obtain ⟨rfl,rfl⟩ := hpost
  have positive := (collectOutputs_props p.outputs hcol).2.1
  have charged (s : Nat) := suffix_exit_reads_ge s p (i :: tail) suffix positive
  have split (s : Nat) : opsReadsAbove s p =
      countGt s (allSrcs pre) + countGt s (allSrcs (i :: tail)) := by
    simp only [opsReadsAbove, hp, sumList_append, sumList_ops_eq_countGt_allSrcs]
  have budget25 := high_reads_at_floor p hv cap
  have budget16 := intermediate_reads_at_floor p hv cap
  have r25 := charged 25
  have r16 := charged 16
  rw [split] at budget25 budget16
  have mul : isMulInst i = true := by
    cases hi : isMulInst i with
    | false => simp [hi] at width; omega
    | true => rfl
  cases i with
  | add | sub | copy => contradiction
  | mul d a b =>
    simp only [isMulInst, ite_true] at width
    refine ⟨pre,tail,m,c,next,c',d,a,b,hp,hr,hs,hfull,hmiss,by omega,by omega,by omega,?_⟩
    intro u x y hx hy hk
    obtain ⟨front,eq,charge,_⟩ := CutMatching.singleton_prefix_charge p hv pre tail
      (.mul d a b) hp hr hs ht u hk
    exact ⟨QuadraticEvaluation.singleton_pivot_source_parity p u hr hs ht hcol hfull hk hx hy
      (by omega),front,eq,charge⟩

/-- The last full pure-read suffix of a floor-cost program has 35 incoming
live addresses. Its prefix consumes none of the ten reads above address 25. -/
theorem cap448_live_cut (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 448) :
    ∃ pre i tail m c next c',
      p.ops = pre ++ i :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧
      (∀ u, InSpan linXorMod (SuffixTrace.pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (SuffixTrace.pureReads next tail) (unitVec u)) ∧
      (liveTau (i :: tail) p.outputs).length = 35 ∧ countGt 25 (allSrcs pre) = 0 := by
  obtain ⟨pre,tail,m,c,next,c',d,a,b,hp,hr,hs,hfull,hmiss,width,high,_,_⟩ :=
    cap448_pivot_cut p hv cap
  exact ⟨pre,.mul d a b,tail,m,c,next,c',hp,hr,hs,hfull,hmiss,width,high⟩

/-- Both the ordered trace and its tagged product graph are drawn from one program.
The ten expensive reads include all operand occurrences and exits. -/
theorem cap448_trace_and_image (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 448) :
    (∃ terminal finalSet,
      FiniteEventResidency.Trace p.outputs
        (FiniteEventResidency.project (p.inputs.zip (symbolicInputs 4)) []) p.ops
        (FiniteEventResidency.project terminal finalSet) ∧
      ∀ a ∈ p.outputs, a ∈ finalSet ∧
        (FiniteEventResidency.project terminal finalSet).cells a = some 4) ∧
    (∃ pre i tail m c next c',
      p.ops = pre ++ i :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧
      (∀ u, InSpan linXorMod (SuffixTrace.pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (SuffixTrace.pureReads next tail) (unitVec u)) ∧
      (liveTau (i :: tail) p.outputs).length = 35 ∧ countGt 25 (allSrcs pre) = 0) ∧
    (∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) =
        FourUse.collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rs = omegaMat4 (f16Mat f)) ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈
          Cap448Physical.joinedProfiles ∧
      ∃ f : Fin 16, 0 < f.val ∧ ¬ HasImageCode rs ks f) :=
  ⟨FiniteEventResidency.program_trace p hv, cap448_live_cut p hv cap,
    cap448_image_obstruction p hv cap⟩

end Matmul4x4.LowerBound
