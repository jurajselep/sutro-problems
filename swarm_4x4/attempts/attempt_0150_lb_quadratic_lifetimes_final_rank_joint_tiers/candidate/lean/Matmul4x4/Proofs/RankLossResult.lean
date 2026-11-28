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
    · simp only [rankLossProjection, linearPorts, dif_neg hj, hq]
      split
      · exact hz
      · rfl
  rwa [eq] at h

/-- These prefix charges at every address threshold share the same last
full-rank pure-read boundary in the actual program. -/
theorem last_full_tiers (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre i tail m c next c', p.ops = pre ++ i :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧
      (∀ u, InSpan linXorMod (pureReads m (i::tail)) (unitVec u)) ∧
      (∃ u, ¬InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      35 ≤ (liveTau (i::tail) p.outputs).length ∧
      (∀ S, countGt S (allSrcs pre) + (35-S) ≤ opsReadsAbove S p + exitReadsAbove S p) := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hcol,hfull,u,hu⟩ :=
    Matmul4x4.Proofs.RankLossBoundary.boundary p hv
  obtain ⟨dual,hz,hadd,hkill,hunit⟩ :=
    Matmul4x4.Proofs.SuffixSeparator.separate_unit _ u hu
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz ⟨u,hunit⟩
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hout := (collectOutputs_props p.outputs hcol).2.1
  let proj := rankLossProjection dual coord
  let seeds := [proj ((memGet next (instDst i)).getD [])]
  have hg := Matmul4x4.Proofs.RankLossGates.single_seed_gate dual coord hz hadd i tail hs hd hkill
  have hlive := certified_suffix_live p (i :: tail) 36 proj
    (rankLossProjection_add dual coord hadd) (rankLossProjection_sub dual coord hadd)
    seeds hrpost hg witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      exact witnesses_span p hcol dual coord row col hcols _ hfull gs
        (pure_read_ports dual hz coord hrpost gs hreads) hfinal)
  simp only [seeds, List.length_cons, List.length_nil] at hlive
  refine ⟨pre,i,tail,m,c,next,c',hp,hr,hs,hfull,⟨u,hu⟩, by omega,?_⟩
  intro S
  have hcut := suffix_exit_reads_ge S p (i :: tail) hrpost hout
  have htotal : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, Matmul4x4.Proofs.CutwidthM1.sumList_ops_eq_countGt_allSrcs,
        Matmul4x4.Proofs.CutwidthM1.sumList_ops_eq_countGt_allSrcs]
  omega

/-- At simultaneous equality of the numerical tier floors, the common prefix
leaves at least fifteen originals unread and uses no address above 25. -/
theorem equality_prefix (p : Program) (hv : ValidMatmul4x4 p)
    (h16 : opsReadsAbove 16 p + exitReadsAbove 16 p = 20)
    (h25 : opsReadsAbove 25 p + exitReadsAbove 25 p = 10) :
    ∃ pre i tail m c next c', p.ops = pre ++ i :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧
      (∀ u, InSpan linXorMod (pureReads m (i::tail)) (unitVec u)) ∧
      (∃ u, ¬InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      countGt 25 (allSrcs pre) = 0 ∧ countGt 16 (allSrcs pre) ≤ 1 ∧
      15 ≤ (unreadIdxs p.inputs pre).length := by
  obtain ⟨pre,i,tail,m,c,next,c',hp,hr,hs,full,miss,_,floor⟩ := last_full_tiers p hv
  obtain ⟨hlen,_,hnd,_,_,_,_⟩ := unpack_valid p hv
  have high := floor 25
  have mid := floor 16
  have unread := prefix_reads_ge 16 hlen hnd pre hr
  exact ⟨pre,i,tail,m,c,next,c',hp,hr,hs,full,miss,by omega,by omega,by omega⟩

/-- At the late one- or two-unread-input boundary the two pieces of the
tier-16 charge are individually determined under equality. -/
theorem last_arrivals (p : Program) (hv : ValidMatmul4x4 p)
    (h16 : opsReadsAbove 16 p + exitReadsAbove 16 p = 20) :
    ∃ pre tail : List Inst, p.ops = pre ++ tail ∧
      let u := (unreadIdxs p.inputs pre).length
      (u = 1 ∨ u = 2) ∧ countGt 16 (allSrcs pre) = 16-u ∧
        countGt 16 (allSrcs tail) + exitReadsAbove 16 p = u+4 := by
  obtain ⟨hlen,_,hnd,f,c,hr,hc⟩ := unpack_valid p hv
  obtain ⟨pre,tail,hp,hu⟩ := exists_unread_m1_split p hlen hnd hr hc
  have hr' : runOps (List.zip p.inputs (symbolicInputs 4)) 0 (pre++tail) = some (f,c) := hp ▸ hr
  obtain ⟨mid,cm,hpre,hpost⟩ := runOps_append pre tail hr'
  have hl := prefix_reads_ge 16 hlen hnd pre hpre
  have ht := suffix_exit_reads_ge 16 p tail hpost (collectOutputs_props p.outputs hc).2.1
  have hw := liveTau_len_ge_add_20 p pre tail hlen hnd hpre hpost hc hu
  unfold opsReadsAbove at h16
  rw [hp, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs] at h16
  exact ⟨pre,tail,hp,hu,by rcases hu with h|h <;> omega,by rcases hu with h|h <;> omega⟩

/-- At any tier, excluding four multiplication reads of a single high original
forces every original above the tier to pay a pure nonmultiplication read. -/
theorem nonmul_at_tier (p : Program) (hv : ValidMatmul4x4 p) (S : Nat)
    (small : ∀ a ∈ p.inputs, S < a →
      traceMulQZHits a (List.zip p.inputs (symbolicInputs 4)) p.ops ≤ 3) :
    32-S ≤ traceNonMulQZero S (List.zip p.inputs (symbolicInputs 4)) p.ops := by
  obtain ⟨hlen,hpos,hnd,f,c,hr,hc⟩ := unpack_valid p hv
  let m := List.zip p.inputs (symbolicInputs 4)
  let high := p.inputs.filter (fun a => decide (a>S))
  have hlo := countGt_ge_sub S p.inputs hpos hnd
  have hc' : high.length = countGt S p.inputs := filter_gt_len_eq_countGt S p.inputs
  have hsum := sumList_le (fun _ : Nat => 1) (fun a => traceNonMulQZHits a m p.ops) high (by
    intro a ha
    obtain ⟨ha,hg⟩ := mem_filter_imp _ ha
    obtain ⟨i,hi,he⟩ := exists_nthDef_of_mem 0 p.inputs ha
    have h := input_4read_amplification p hlen hr hc ⟨i,hlen ▸ hi⟩
    change 4 ≤ 4*traceNonMulQZHits (nthDef 0 p.inputs i) m p.ops +
      traceMulQZHits (nthDef 0 p.inputs i) m p.ops at h
    rw [he] at h
    have hsmall := small a ha (of_decide_eq_true hg)
    dsimp only [m] at *
    omega)
  have hub := sumList_nonMulHits_le S p.ops (noDup_filter _ hnd)
    (fun a (ha : a ∈ high) => of_decide_eq_true (mem_filter_imp _ ha).2) m
  rw [sumList_const, Nat.one_mul] at hsum
  change sumList (fun a => traceNonMulQZHits a m p.ops) high ≤ traceNonMulQZero S m p.ops at hub
  dsimp only [m] at *
  omega

/-- The linear and contracted quadratic output pivots use the same cut memory. -/
theorem rank_loss_reads (p : Program) (hv : ValidMatmul4x4 p) (S : Nat) :
    35 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,floor⟩ := last_full_tiers p hv
  have := floor S
  omega

end Matmul4x4.Proofs.RankLossResult
