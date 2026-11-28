import Matmul4x4.Proofs.RankLossBoundary
import Matmul4x4.Proofs.RankLossGates
import Matmul4x4.Proofs.RankLossPivots
import Matmul4x4.Proofs.SuffixTrace
import Matmul4x4.Proofs.SuffixSeparator

namespace Matmul4x4.Proofs.RankLossResult

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Matmul4x4.Proofs.DependencyPaths
open Matmul4x4.Proofs.RankLossPivots Matmul4x4.Proofs.SuffixTrace
open Matmul4x4.Proofs.CutwidthM1

private theorem pure_read_ports (dual : LinVec → Bool) (hz : dual vZero = false)
    (coord : Fin 4 → Fin 32) {m f : Mem} {c cf : Nat} {post : List Inst}
    (hr : runOps m c post = some (f,cf)) (gs : List (Nat → Bool))
    (hreads : ∀ pre i rest m₁ c₁ a v, post = pre ++ i :: rest →
      runOps m c pre = some (m₁,c₁) → a ∈ instSrcs i → memGet m₁ a = some v →
      InSpan portSpace gs (rankLossProjection dual coord v)) :
    ∀ u ∈ pureReads m post, InSpan portSpace gs (linearPorts u) := by
  intro u hu
  obtain ⟨pre,i,rest,m₁,c₁,a,v,he,hp,ha,hv,hq,rfl⟩ := reads_source hr hu
  have h := hreads pre i rest m₁ c₁ a v he hp ha hv
  have eq : rankLossProjection dual coord v = linearPorts (lOfPoly v) := by
    funext j
    by_cases hj : j < 32
    · simp [hj, rankLossProjection, linearPorts]
    · simp only [rankLossProjection, linearPorts, dite_eq_right hj, hq]
      split
      · exact hz
      · rfl
  rwa [eq] at h

/-- Count joint linear and contracted-output demand with an explicit basis
for the projected suffix products. -/
private theorem critical_cut_live (p : Program) (i : Inst) (tail : List Inst)
    {m f : Mem} {c cf : Nat} (hrpost : runOps m c (i :: tail) = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (hadd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (row col : Fin 4 → Fin 4) (coord : Fin 4 → Fin 32) (hcols : ∀ j t : Fin 4,
      dual (iota (cOut (row j) (col j)) (coord t)) = (j == t))
    (seeds : List (Nat → Bool))
    (hgate : ∀ pre inst rest m₁ m₂ c₁ c₂, i :: tail = pre ++ inst :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ inst = some (m₂,c₂) → instDst inst ∈ liveAt rest p.outputs →
      MulPorts (rankLossProjection dual coord) seeds inst m₁ m₂) :
    36 ≤ (liveTau (i :: tail) p.outputs).length + seeds.length := by
  exact certified_live_count p (i :: tail) 36 (rankLossProjection dual coord)
    (rankLossProjection_add dual coord hadd) (rankLossProjection_sub dual coord hadd)
    seeds hrpost hgate witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      exact witnesses_span p hcol dual coord row col hcols _ hfull gs
        (pure_read_ports dual hz coord hrpost gs hreads) hfinal)

/-- At the last boundary where pure suffix reads still span all input units,
the linear and contracted quadratic output pivots share the same cut memory. -/
theorem rank_loss_reads (p : Program) (hv : ValidMatmul4x4 p) (S : Nat) :
    35 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hcol,hfull,u,hu⟩ :=
    Matmul4x4.Proofs.RankLossBoundary.boundary p hv
  obtain ⟨dual,hz,hadd,hkill,hunit⟩ :=
    Matmul4x4.Proofs.SuffixSeparator.separate_unit _ u hu
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz ⟨u,hunit⟩
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  let seeds := [rankLossProjection dual coord ((memGet next (instDst i)).getD [])]
  have hg := Matmul4x4.Proofs.RankLossGates.single_seed_gate dual coord hz hadd i tail p.outputs hs hd hkill
  have hcut := critical_cut_live p i tail hrpost hcol hfull dual hz hadd row col coord hcols seeds hg
  have htotal : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, Matmul4x4.Proofs.CutwidthM1.sumList_ops_eq_countGt_allSrcs,
        Matmul4x4.Proofs.CutwidthM1.sumList_ops_eq_countGt_allSrcs]
  have hcharge := suffix_exit_reads_ge S p (i :: tail) hrpost (collectOutputs_props p.outputs hcol).2.1
  simp only [seeds, List.length_cons, List.length_nil] at hcut
  omega

private theorem repeated_high_read (S a : Nat) (pre rest : List Nat)
    (ha : S < a) (hrest : a ∈ rest) :
    countGt S (dedupNat (pre ++ a :: rest)) + 1 ≤ countGt S (pre ++ a :: rest) := by
  induction pre with
  | nil =>
    rw [List.nil_append]
    simp only [dedupNat, ite_eq_left (decide_eq_true hrest), countGt, sumList_cons,
      b2n_decide_pos ha]
    have h := countGt_dedupNat_le S rest
    unfold countGt at h
    omega
  | cons b pre ih =>
    rw [List.cons_append]
    by_cases hb : b ∈ pre ++ a :: rest
    · simp only [dedupNat, ite_eq_left (decide_eq_true hb), countGt, sumList_cons]
      unfold countGt at ih
      omega
    · have he : decide (b ∈ pre ++ a :: rest) ≠ true := by simpa using hb
      simp only [dedupNat, ite_eq_right he, countGt, sumList_cons]
      unfold countGt at ih
      omega

private theorem mem_src_of_live_dst (i : Inst) (tail : List Inst) (outs : List Nat)
    (hlive : instDst i ∈ liveAt (i :: tail) outs) : instDst i ∈ instSrcs i := by
  simpa [liveAt, readBeforeWrite] using hlive

private theorem saturated_head_destination (p : Program) (i : Inst) (tail : List Inst)
    {m f : Mem} {c cf : Nat} (hr : runOps m c (i :: tail) = some (f,cf))
    (hpos : ∀ a ∈ p.outputs, a ≥ 1)
    (hbudget : countGt 25 (allSrcs (i :: tail)) + exitReadsAbove 25 p ≤ 10)
    (hwidth : 35 ≤ (liveTau (i :: tail) p.outputs).length)
    (hused : instDst i ∈ liveAt tail p.outputs) :
    instDst i ∈ instSrcs i ∧ instDst i ≤ 25 := by
  let reads := allSrcs (i :: tail) ++ p.outputs
  let distinct := dedupNat reads
  let live := liveTau (i :: tail) p.outputs
  have hlive_sub : ∀ a ∈ live, a ∈ distinct := by
    intro a ha
    exact (mem_dedupNat reads).mpr
      (liveAt_sub_allSrcs_append_outs _ _ ((mem_dedupNat _).mp ha))
  have hread_pos : ∀ a ∈ distinct, a ≥ 1 := by
    intro a ha
    rcases List.mem_append.mp ((mem_dedupNat reads).mp ha) with hm | hm
    · exact allSrcs_pos_of_runOps _ hr _ hm
    · exact hpos a hm
  have hreads : countGt 25 reads ≤ 10 := by
    simpa [reads, countGt_append, exitReadsAbove] using hbudget
  have hbound := countGt_ge_sub 25 distinct hread_pos (noDup_dedupNat _)
  have hsub := noDup_sublist_le 0 (noDup_dedupNat (liveAt (i :: tail) p.outputs)) hlive_sub
  change live.length ≤ distinct.length at hsub
  have hcount := countGt_dedupNat_le 25 reads
  have heq : distinct.length ≤ live.length := by
    change 35 ≤ live.length at hwidth
    change countGt 25 distinct ≤ countGt 25 reads at hcount
    omega
  have hdst : instDst i ∈ distinct := by
    apply (mem_dedupNat reads).mpr
    have h := liveAt_sub_allSrcs_append_outs tail p.outputs hused
    simpa [reads, allSrcs, List.append_assoc] using
      (List.mem_append_right (instSrcs i) h)
  have hsrc : instDst i ∈ instSrcs i := by
    apply mem_src_of_live_dst i tail p.outputs
    apply (mem_dedupNat _).mp
    change instDst i ∈ live
    apply Classical.byContradiction
    intro hmiss
    have hlen := noDup_sublist_le 0 (xs := instDst i :: live) (ys := distinct)
      ⟨hmiss, noDup_dedupNat _⟩ (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hm
        · exact hdst
        · exact hlive_sub a hm)
    simp only [List.length_cons] at hlen
    omega
  refine ⟨hsrc, ?_⟩
  apply Classical.byContradiction
  intro hhigh
  have hd : 25 < instDst i := by omega
  obtain ⟨left, right, hsplit⟩ := List.append_of_mem hsrc
  have hrepeat := repeated_high_read 25 (instDst i) left (right ++ (allSrcs tail ++ p.outputs))
    hd (List.mem_append_right _ (liveAt_sub_allSrcs_append_outs tail p.outputs hused))
  have hrewrite : reads = left ++ instDst i :: (right ++ (allSrcs tail ++ p.outputs)) := by
    simp [reads, allSrcs, hsplit, List.append_assoc]
  rw [← hrewrite] at hrepeat
  change countGt 25 distinct + 1 ≤ countGt 25 reads at hrepeat
  change 35 ≤ live.length at hwidth
  omega

/-- With ten high reads, the critical head must supply a nonzero projected
product. If the head cannot supply this seed, 36 independent demands cross
the boundary and force at least eleven reads above address 25. -/
theorem rank_loss_critical_product (p : Program) (hv : ValidMatmul4x4 p)
    (hbudget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    ∃ (pre : List Inst) (i : Inst) (tail : List Inst) (m : Mem) (c : Nat)
      (next : Mem) (c' : Nat) (dual : LinVec → Bool) (coord : Fin 4 → Fin 32),
      p.ops = pre ++ i :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧
      (∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u)) ∧
      (∀ u ∈ pureReads next tail, dual u = false) ∧
      countGt 25 (allSrcs pre) = 0 ∧ instDst i ∈ liveAt tail p.outputs ∧
      instDst i ∈ instSrcs i ∧ instDst i ≤ 25 ∧ isMulInst i = true ∧
      rankLossProjection dual coord ((memGet next (instDst i)).getD []) ≠ portSpace.zero := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hcol,hfull,u,hu⟩ :=
    Matmul4x4.Proofs.RankLossBoundary.boundary p hv
  obtain ⟨dual,hz,hadd,hkill,hunit⟩ :=
    Matmul4x4.Proofs.SuffixSeparator.separate_unit _ u hu
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz ⟨u,hunit⟩
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have htotal : opsReadsAbove 25 p = countGt 25 (allSrcs pre) + countGt 25 (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, Matmul4x4.Proofs.CutwidthM1.sumList_ops_eq_countGt_allSrcs,
        Matmul4x4.Proofs.CutwidthM1.sumList_ops_eq_countGt_allSrcs]
  let seed := rankLossProjection dual coord ((memGet next (instDst i)).getD [])
  have hg := Matmul4x4.Proofs.RankLossGates.single_seed_gate dual coord hz hadd i tail p.outputs hs hd hkill
  have hcut := critical_cut_live p i tail hrpost hcol hfull dual hz hadd row col coord hcols [seed] hg
  have hcharge := suffix_exit_reads_ge 25 p (i :: tail) hrpost (collectOutputs_props p.outputs hcol).2.1
  have hpre : countGt 25 (allSrcs pre) = 0 := by simp at hcut; omega
  have hhead : instDst i ∈ liveAt tail p.outputs ∧ isMulInst i = true ∧ seed ≠ portSpace.zero := by
    apply Classical.byContradiction
    intro bad
    have hzero : isMulInst i = true → instDst i ∈ liveAt tail p.outputs → InSpan portSpace [] seed := by
      intro hi hlive
      have he : seed = portSpace.zero := Classical.byContradiction (fun hne => bad ⟨hlive,hi,hne⟩)
      rw [he]
      exact inSpan_zero portSpace []
    have hg₀ := Matmul4x4.Proofs.RankLossGates.critical_gate dual coord hz hadd i tail p.outputs hs hd hkill [] hzero
    have hcut₀ := critical_cut_live p i tail hrpost hcol hfull dual hz hadd row col coord hcols [] hg₀
    simp at hcut₀
    omega
  obtain ⟨hused, hmul, hseed⟩ := hhead
  have hwidth : 35 ≤ (liveTau (i :: tail) p.outputs).length := by simp at hcut; omega
  have htailBudget : countGt 25 (allSrcs (i :: tail)) + exitReadsAbove 25 p ≤ 10 := by omega
  obtain ⟨hsrc, hcheap⟩ := saturated_head_destination p i tail hrpost
    (collectOutputs_props p.outputs hcol).2.1 htailBudget hwidth hused
  exact ⟨pre,i,tail,m,c,next,c',dual,coord,hp,hr,hs,hfull,hkill,hpre,hused,hsrc,hcheap,hmul,hseed⟩

end Matmul4x4.Proofs.RankLossResult
