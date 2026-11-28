import Matmul4x4.Proofs.PivotFirstReads
import Matmul4x4.Proofs.DeadStore
import Matmul4x4.Proofs.Floor449Tiers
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

open FourUse CutwidthM1 SuffixTrace

/-- A cap-449 trace has a multiplication pivot, with at most one
above-16 source read before its last full pure-read suffix. At a
singleton separator the pivot sources have opposite parity and the
prefix contains three essential products touching that coordinate. -/
theorem cap449_pivot_cut (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 449) :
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
  obtain ⟨_,_,_,budget16,budget25,_,_⟩ := Floor449Tiers.at_floor p hv cap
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
          3 ≤ (front.filter (hasU u)).length :=
  cap449_pivot_cut p hv (by omega)

open SpaceTime

/-- At the multiplication pivot every address read anywhere in the entire
program is simultaneously live. An instruction may write elsewhere, but no
operand or exit reads that extra address. -/
theorem cap449_all_read_addresses_live (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    ∃ pre tail d a b,
      p.ops=pre ++ .mul d a b :: tail ∧
      countGt 25 (allSrcs pre)=0 ∧ countGt 16 (allSrcs pre)≤1 ∧
      ∀ x, x∈liveTau (.mul d a b :: tail) p.outputs ↔ x∈Floor449Tiers.reads p := by
  obtain ⟨pre,tail,_,_,_,_,d,a,b,hp,_,_,_,_,len,hi,mid,_⟩ := cap449_pivot_cut p hv cap
  let post := .mul d a b :: tail
  let live := liveTau post p.outputs
  let dd := dedupNat (Floor449Tiers.reads p)
  have cover (x) (hx : x∈live) : x∈dd := by
    apply (mem_dedupNat _).mpr
    obtain localRead|exitRead := List.mem_append.mp (liveAt_sub_allSrcs_append_outs post _
      ((mem_dedupNat _).mp hx))
    · apply List.mem_append_left
      rw [hp,allSrcs_append]
      exact List.mem_append_right _ localRead
    · exact List.mem_append_right _ exitRead
  have size : dd.length=35 := (Floor449Tiers.global_addresses p hv cap).1
  have liveSize : live.length=35 := len
  refine ⟨pre,tail,d,a,b,hp,hi,mid,?_⟩
  intro x
  refine ⟨fun hx => (mem_dedupNat _).mp (cover x hx),?_⟩
  intro hx
  apply Classical.byContradiction
  intro notLive
  have nd : NoDup (x::live) := ⟨notLive,noDup_dedupNat _⟩
  have upper := noDup_sublist_le 0 nd (ys:=dd) (fun y hy => by
    rcases List.mem_cons.mp hy with eq|mem
    · exact eq ▸ (mem_dedupNat _).mpr hx
    · exact cover y mem)
  simp [size,liveSize] at upper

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


/-- Every instruction in a cost-449 program produces a value consumed
before the destination is overwritten or observed at program exit. -/
theorem cap449_every_store_live (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449)
    (pre tail : List Inst) (i : Inst) (h : p.ops=pre++i::tail) :
    instDst i ∈ liveAt tail p.outputs := by
  apply Classical.byContradiction
  intro dead
  obtain ⟨smaller,eq⟩ := DeadStore.erase_dead p hv pre tail i h dead
  have lower : 449 ≤ ({p with ops := pre++tail} : Program).cost :=
    matmul_4x4_lower_bound _ smaller
  have positive (a : Nat) : 1≤addrCost a := ceilSqrtAux_ge_self _ _ _
  have charge : 0<instReadCost i := by
    cases i <;> simp only [instReadCost] <;> rename_i s <;> have := positive s <;> omega
  omega

#print axioms cap449_every_store_live

/-- Covering all 35 distinct positive read addresses costs at least
19 reads above 16. This applies even to a reordered list of occurrences. -/
private theorem cover19 (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) (xs : List Nat)
    (cover : ∀ x, x∈xs ↔ x∈Floor449Tiers.reads p) : 19≤countGt 16 xs := by
  have size := (Floor449Tiers.global_addresses p hv cap).1
  have order := noDup_sublist_le 0 (noDup_dedupNat (Floor449Tiers.reads p))
    (ys:=dedupNat xs) (fun x mem => (mem_dedupNat _).mpr ((cover x).mpr ((mem_dedupNat _).mp mem)))
  obtain ⟨_,_,_,_,_,run,out⟩ := unpack_valid p hv
  have pos (x) (mem : x∈dedupNat xs) : 1≤x := by
    obtain h|h := List.mem_append.mp ((cover x).mp ((mem_dedupNat _).mp mem))
    · exact allSrcs_pos_of_runOps p.ops run x h
    · exact (collectOutputs_props p.outputs out).2.1 x h
  have min := countGt_ge_sub 16 _ pos (noDup_dedupNat xs)
  have max := countGt_dedupNat_le 16 xs
  omega

/-- Overwriting an operand above 16 spends the one extra read in that
tier, so no prefix instruction can have read anything above 16. -/
private theorem cap449_pivot_tier_tradeoff_live (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    ∃ pre tail d a b, p.ops=pre ++ .mul d a b :: tail ∧
      d ∈ liveAt tail p.outputs ∧ (d=a ∨ d=b) ∧ 1≤d ∧ d≤25 ∧
      countGt 25 (allSrcs pre)=0 ∧ countGt 16 (allSrcs pre) + b2n (decide (16<d)) ≤ 1 ∧
      (∀ x, x ∈ liveTau (.mul d a b :: tail) p.outputs ↔ x ∈ Floor449Tiers.reads p) := by
  obtain ⟨pre,tail,d,a,b,hp,hi,_,live⟩ := cap449_all_read_addresses_live p hv cap
  have later : d∈liveAt tail p.outputs := cap449_every_store_live p hv cap pre tail _ hp
  have consumed := liveAt_sub_allSrcs_append_outs _ _ later
  let rest := allSrcs tail ++ p.outputs
  have split : Floor449Tiers.reads p = allSrcs pre ++ [a,b] ++ rest := by
    simp [rest,Floor449Tiers.reads,hp,allSrcs_append,allSrcs,instSrcs,List.append_assoc]
  have cover (x) : x ∈ [a,b] ++ rest ↔ x∈Floor449Tiers.reads p := by
    refine ⟨fun h => ?_,fun h => ?_⟩
    · rw [split,List.append_assoc]
      exact List.mem_append_right _ h
    · have found := liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp ((live x).mpr h))
      simpa [rest,allSrcs,instSrcs] using found
  have stream := (cover d).mp (List.mem_append_right _ consumed)
  have both : d=a ∨ d=b := by
    simpa [liveAt,readBeforeWrite,instSrcs,instDst] using (mem_dedupNat _).mp ((live d).mpr stream)
  have bound : d≤25 := by
    apply Nat.le_of_not_gt
    intro big
    have nd := (Floor449Tiers.global_addresses p hv cap).2.2
    rw [split,List.filter_append] at nd
    exact (List.nodup_append.mp nd).2.2 d
      (List.mem_filter.mpr ⟨List.mem_append_right _ (by simpa using both),decide_eq_true big⟩)
      d (List.mem_filter.mpr ⟨consumed,decide_eq_true big⟩) rfl
  obtain ⟨_,_,_,_,_,run,out⟩ := unpack_valid p hv
  have positive : 1≤d := by
    obtain h|h := List.mem_append.mp stream
    · exact allSrcs_pos_of_runOps p.ops run d h
    · exact (collectOutputs_props p.outputs out).2.1 d h
  refine ⟨pre,tail,d,a,b,hp,later,both,positive,bound,hi,?_,live⟩
  have budget : countGt 16 (Floor449Tiers.reads p)=20 := by
    rw [Floor449Tiers.reads,countGt_append,←sumList_ops_eq_countGt_allSrcs]
    exact (Floor449Tiers.at_floor p hv cap).2.2.2.1
  rw [split,countGt_append,countGt_append] at budget
  change countGt 16 (allSrcs pre) + (b2n (decide (16<a)) + (b2n (decide (16<b)) + 0)) +
    countGt 16 rest = 20 at budget
  have red (x y : Nat) (eq : d=x) (cov : ∀ z, z ∈ [x,y]++rest ↔ z∈Floor449Tiers.reads p) :
      19≤b2n (decide (16<y)) + countGt 16 rest := by
    apply cover19 p hv cap (y::rest)
    intro z
    rw [←cov]
    simp only [List.cons_append,List.nil_append,List.mem_cons]
    constructor
    · exact Or.inr
    · rintro (hz|h)
      · exact Or.inr ((hz.trans eq.symm) ▸ consumed)
      · exact h
  rcases both with e|e
  · have h := red a b e cover
    subst d
    omega
  · have h := red b a e (fun z => by
      rw [←cover]
      simp only [List.cons_append,List.nil_append,List.mem_cons]
      grind)
    subst d
    omega

theorem cap449_pivot_tier_tradeoff (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost≤449) :
    ∃ pre tail d a b, p.ops=pre ++ .mul d a b :: tail ∧
      d ∈ liveAt tail p.outputs ∧ (d=a ∨ d=b) ∧ 1≤d ∧ d≤25 ∧
      countGt 25 (allSrcs pre)=0 ∧ countGt 16 (allSrcs pre) + b2n (decide (16<d)) ≤ 1 := by
  obtain ⟨pre,tail,d,a,b,eq,later,operand,pos,bound,hi,mid,_⟩ :=
    cap449_pivot_tier_tradeoff_live p hv cap
  exact ⟨pre,tail,d,a,b,eq,later,operand,pos,bound,hi,mid⟩

#print axioms cap449_pivot_tier_tradeoff
open PivotFirstReads

private theorem pivot_within_last_unread (p : Program) (pre tail late post : List Inst)
    (d a b : Nat) (hp : p.ops = pre ++ .mul d a b :: tail) (hl : p.ops = late ++ post)
    (small : countGt 16 (allSrcs pre) ≤ 1) (big : 14 ≤ countGt 16 (allSrcs late)) :
    (pre ++ [Inst.mul d a b]).IsPrefix late := by
  have left : (pre ++ [Inst.mul d a b]).IsPrefix p.ops :=
    ⟨tail, by simpa [List.append_assoc] using hp.symm⟩
  have right : late.IsPrefix p.ops := ⟨post,hl.symm⟩
  apply List.prefix_of_prefix_length_le left right
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨rest,eq⟩ := List.prefix_of_prefix_length_le right left (Nat.le_of_lt gt)
  have charge : countGt 16 (allSrcs (pre ++ [Inst.mul d a b])) ≤ 3 := by
    rw [allSrcs_append,countGt_append]
    have ha := b2n_le_one (decide (16<a))
    have hb := b2n_le_one (decide (16<b))
    change countGt 16 (allSrcs pre) + (b2n (decide (16<a)) + (b2n (decide (16<b)) + 0)) ≤ 3
    omega
  rw [←eq,allSrcs_append,countGt_append] at charge
  omega

/-- A cost-449 rank-loss pivot overwrites a cell in 1–16. Every high
pivot operand is a first read of an original input and its original value
must be read later. The two operand occurrences share this single budget. -/
theorem cap449_pivot_first_reads (p : Program) (hv : ValidMatmul4x4 p) (cap : p.cost ≤ 449) :
    ∃ pre tail d a b, p.ops = pre ++ .mul d a b :: tail ∧
      d ∈ liveAt tail p.outputs ∧ (d=a ∨ d=b) ∧ 1≤d ∧ d≤16 ∧
      countGt 25 (allSrcs pre)=0 ∧
      countGt 16 (allSrcs pre) + b2n (decide (16<a)) + b2n (decide (16<b)) ≤ 1 ∧
      (∀ x, x ∈ liveTau (.mul d a b :: tail) p.outputs ↔ x ∈ Floor449Tiers.reads p) ∧
      ∀ x ∈ [a,b], 16<x → x≤25 ∧ x∈p.inputs ∧ x∉allSrcs pre ∧
        x∈liveAt tail p.outputs ∧ x≠d := by
  obtain ⟨pre,tail,d,a,b,hp,dlive,operand,pos,_,hi,mid,live⟩ :=
    cap449_pivot_tier_tradeoff_live p hv cap
  obtain ⟨late,post,hl,_,large,unique,orig,_⟩ := last_unread_prefix p hv cap
  have small : countGt 16 (allSrcs pre) ≤ 1 := by omega
  obtain ⟨bridge,eq⟩ := pivot_within_last_unread p pre tail late post d a b hp hl small large
  rw [←eq,List.append_assoc,allSrcs_append,List.filter_append] at unique
  have get (x : Nat) (mem : x∈[a,b]) (high : 16<x) :
      x∈p.inputs ∧ x∉allSrcs pre ∧ x∈liveAt tail p.outputs ∧ x≠d := by
    have suffix : x ∈ allSrcs ([Inst.mul d a b] ++ bridge) := by
      rw [allSrcs_append]
      exact List.mem_append_left _ (by simpa [allSrcs,instSrcs] using mem)
    have later : x∈allSrcs late := by
      rw [←eq,List.append_assoc,allSrcs_append]
      exact List.mem_append_right _ suffix
    have input := orig x later high
    have quiet : x∉allSrcs pre := by
      intro old
      exact (List.nodup_append.mp unique).2.2 x
        (List.mem_filter.mpr ⟨old,decide_eq_true high⟩) x
        (List.mem_filter.mpr ⟨suffix,decide_eq_true high⟩) rfl
    obtain ⟨hin,_,_,_,_,_,_⟩ := unpack_valid p hv
    obtain ⟨j,hj,rfl⟩ := exists_nthDef_of_mem 0 p.inputs input
    rw [hin] at hj
    exact ⟨input,quiet,unread_input_survives_mul p hv pre tail d a b hp ⟨j,hj⟩ quiet⟩
  have low : d≤16 := by
    apply Nat.le_of_not_gt
    intro h
    exact (get d (by simpa using operand) h).2.2.2 rfl
  let rest := allSrcs tail ++ p.outputs
  have split : Floor449Tiers.reads p = allSrcs pre ++ ([a,b] ++ rest) := by
    simp [rest,Floor449Tiers.reads,hp,allSrcs_append,allSrcs,instSrcs,List.append_assoc]
  have cover (x : Nat) : x ∈ [a,b] ++ rest ↔ x ∈ Floor449Tiers.reads p := by
    refine ⟨fun h => split.symm ▸ List.mem_append_right _ h,?_⟩
    intro h
    have found := liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp ((live x).mpr h))
    simpa [rest,allSrcs,instSrcs,List.append_assoc] using found
  have high_suffix (x : Nat) (mem : x∈[a,b]) (high : 16<x) : x∈rest :=
    liveAt_sub_allSrcs_append_outs _ _ (get x mem high).2.2.1
  have posHigh (x : Nat) (mem : x∈[a,b]) (high : 16<x) : x≤25 := by
    apply Nat.le_of_not_gt
    intro gt
    have nd := (Floor449Tiers.global_addresses p hv cap).2.2
    rw [split,List.filter_append,List.filter_append] at nd
    have uniq := (List.nodup_append.mp nd).2.1
    exact (List.nodup_append.mp uniq).2.2 x
      (List.mem_filter.mpr ⟨mem,decide_eq_true gt⟩) x
      (List.mem_filter.mpr ⟨high_suffix x mem high,decide_eq_true gt⟩) rfl
  have budget : countGt 16 (Floor449Tiers.reads p)=20 := by
    rw [Floor449Tiers.reads,countGt_append,←sumList_ops_eq_countGt_allSrcs]
    exact (Floor449Tiers.at_floor p hv cap).2.2.2.1
  rw [split,countGt_append,countGt_append] at budget
  change countGt 16 (allSrcs pre) + ((b2n (decide (16<a)) + (b2n (decide (16<b)) + 0)) +
    countGt 16 rest) = 20 at budget
  have charge : countGt 16 (allSrcs pre) + b2n (decide (16<a)) + b2n (decide (16<b)) ≤ 1 := by
    by_cases aa : 16<a <;> by_cases bb : 16<b
    · rcases operand with rfl | rfl <;> omega
    · have count := cover19 p hv cap (b::rest) (fun x => by
        rw [←cover x]
        simp only [List.cons_append,List.nil_append,List.mem_cons]
        constructor
        · intro h
          exact Or.inr h
        · rintro (rfl|h)
          · exact Or.inr (high_suffix _ (by simp) aa)
          · exact h)
      change 19≤b2n (decide (16<b))+countGt 16 rest at count
      simp [bb,b2n] at count
      omega
    · have count := cover19 p hv cap (a::rest) (fun x => by
        rw [←cover x]
        simp only [List.cons_append,List.nil_append,List.mem_cons]
        constructor
        · rintro (h|h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h|rfl|h)
          · exact Or.inl h
          · exact Or.inr (high_suffix _ (by simp) bb)
          · exact Or.inr h)
      change 19≤b2n (decide (16<a))+countGt 16 rest at count
      simp [aa,b2n] at count
      omega
    · simpa [aa,bb,b2n] using small
  exact ⟨pre,tail,d,a,b,hp,dlive,operand,pos,low,hi,charge,live,
    fun x hx high => ⟨posHigh x hx high,get x hx high⟩⟩


/-- At most one extra occurrence beyond the distinct footprint is above
16. Two repeated addresses would spend two such occurrences. -/
theorem cap449_high_repeat_budget (p : Program) (hv : ValidMatmul4x4 p)
    (cap : p.cost ≤ 449) (a b : Nat) (ha : 16<a) (hb : 16<b)
    (ra : 2≤(Floor449Tiers.reads p).count a)
    (rb : 2≤(Floor449Tiers.reads p).count b) : a=b := by
  apply Classical.byContradiction
  intro ne
  let xs := Floor449Tiers.reads p
  have hax : a∈xs := List.count_pos_iff.mp (by change 0 < (Floor449Tiers.reads p).count a; omega)
  have rbx : 2≤(xs.erase a).count b := by rwa [List.count_erase_of_ne (Ne.symm ne)]
  have hbx : b∈xs.erase a := List.count_pos_iff.mp (by omega)
  have coverErase (ys : List Nat) (x : Nat) (r : 2≤ys.count x) (z : Nat) :
      z∈ys.erase x ↔ z∈ys := by
    by_cases e : z=x
    · subst z
      rw [←List.count_pos_iff,←List.count_pos_iff,List.count_erase_self]
      omega
    · exact List.mem_erase_of_ne e
  have cover (z : Nat) : z∈(xs.erase a).erase b ↔ z∈Floor449Tiers.reads p :=
    (coverErase _ _ rbx z).trans (coverErase _ _ ra z)
  have lower := cover19 p hv cap _ cover
  have countErase (ys : List Nat) (x : Nat) (hx : x∈ys) (high : 16<x) :
      countGt 16 (ys.erase x) + 1 = countGt 16 ys := by
    induction ys with
    | nil => contradiction
    | cons y ys ih =>
      by_cases e : y=x
      · subst y
        simp only [List.erase_cons,beq_self_eq_true,ite_true]
        change countGt 16 ys + 1 = b2n (decide (16<x)) + countGt 16 ys
        simp [high,b2n]
        omega
      · have mem : x∈ys := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
        simp only [List.erase_cons,beq_eq_false_iff_ne.mpr e,Bool.false_eq_true,ite_false]
        change b2n (decide (16<y)) + countGt 16 (ys.erase x) + 1 =
          b2n (decide (16<y)) + countGt 16 ys
        have := ih mem
        omega
  have first := countErase xs a hax ha
  have second := countErase (xs.erase a) b hbx hb
  have total : countGt 16 xs = 20 := by
    change countGt 16 (Floor449Tiers.reads p) = 20
    rw [Floor449Tiers.reads,countGt_append,←sumList_ops_eq_countGt_allSrcs]
    exact (Floor449Tiers.at_floor p hv cap).2.2.2.1
  omega

/-- An original above 16 whose first physical read is a multiplication
must spend the unique repeat. This also handles a shared multiplication:
each source is charged as an occurrence at its own address. -/
theorem cap449_first_mul_high_repeat (p : Program) (hv : ValidMatmul4x4 p)
    (cap : p.cost ≤ 449) (pre tail : List Inst) (d a b : Nat)
    (eq : p.ops = pre ++ .mul d a b :: tail) (u : Fin 32)
    (quiet : nthDef 0 p.inputs u.val ∉ allSrcs pre)
    (read : nthDef 0 p.inputs u.val ∈ [a,b]) :
    2≤(Floor449Tiers.reads p).count (nthDef 0 p.inputs u.val) ∧
      nthDef 0 p.inputs u.val≤25 := by
  let x := nthDef 0 p.inputs u.val
  have later := liveAt_sub_allSrcs_append_outs _ _
    (unread_input_survives_mul p hv pre tail d a b eq u quiet).1
  have stream : Floor449Tiers.reads p = allSrcs pre ++ ([a,b] ++ (allSrcs tail ++ p.outputs)) := by
    simp [Floor449Tiers.reads,eq,allSrcs_append,allSrcs,instSrcs,List.append_assoc]
  have repeats : 2≤(Floor449Tiers.reads p).count x := by
    have c1 : 0<[a,b].count x := List.count_pos_iff.mpr read
    have c2 : 0<(allSrcs tail ++ p.outputs).count x := List.count_pos_iff.mpr later
    rw [stream,List.count_append,List.count_append]
    omega
  have le : x≤25 := by
    apply Nat.le_of_not_gt
    intro gt
    have nd := (Floor449Tiers.global_addresses p hv cap).2.2
    have c := List.Nodup.count (a := x) nd
    rw [List.count_filter (a := x) (l := Floor449Tiers.reads p) (p := fun y => decide (25<y)) (decide_eq_true gt)] at c
    split at c <;> omega
  exact ⟨repeats,le⟩

#print axioms cap449_high_repeat_budget
#print axioms cap449_first_mul_high_repeat
#print axioms cap449_pivot_first_reads
end Matmul4x4.LowerBound
