import Matmul4x4.Proofs.CutWindows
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

/-- At the last boundary where pure suffix reads still span all input units,
the linear and contracted quadratic output pivots share the same cut memory. -/
theorem rank_loss_cut (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre post : List Inst, p.ops = pre ++ post ∧ 35 ≤ (liveTau post p.outputs).length ∧
      ∀ S, 35 - S ≤ countGt S (allSrcs post) + exitReadsAbove S p := by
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
  have hcut (S : Nat) := CutWindows.certified_window_reads S 36 (i :: tail) p.outputs p.outputs proj
    (rankLossProjection_add dual coord hadd) (rankLossProjection_sub dual coord hadd)
    seeds hrpost hout hout (fun _ ha _ _ => Or.inr ha) hg witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      exact witnesses_span p hcol dual coord row col hcols _ hfull gs
        (pure_read_ports dual hz coord hrpost gs hreads) hfinal)
  refine ⟨pre, i :: tail, hp, ?_, ?_⟩
  · have hw := (hcut 0).1
    simp only [seeds, List.length_cons, List.length_nil] at hw
    omega
  · intro S
    have hr := (hcut S).2
    simp only [seeds, List.length_cons, List.length_nil] at hr
    unfold exitReadsAbove
    omega

theorem rank_loss_reads (p : Program) (hv : ValidMatmul4x4 p) (S : Nat) :
    35 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨pre, post, hp, _, hcut⟩ := rank_loss_cut p hv
  have h := hcut S
  unfold opsReadsAbove
  rw [hp, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  omega

/-- At a common rank-loss cut, a high read of a freshly written version
    adds to the cut reserve and to any already incurred prefix reads. -/
theorem fresh_rank_loss_tradeoff (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre post : List Inst, p.ops = pre ++ post ∧ 35 ≤ (liveTau post p.outputs).length ∧
      ∀ (S : Nat) (window : List Inst) (reader : Inst) (tail : List Inst) (a : Nat),
        post = window ++ reader :: tail → S < a → a ∈ window.map instDst →
        a ∈ instSrcs reader →
        36 + countGt S (allSrcs pre) ≤ S + opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨pre, post, hp, hw, _⟩ := rank_loss_cut p hv
  refine ⟨pre, post, hp, hw, ?_⟩
  intro S window reader tail a he ha hd hs
  obtain ⟨_, _, _, f, cf, hall, hcol⟩ := unpack_valid p hv
  rw [hp] at hall
  obtain ⟨m, c, _, hr⟩ := runOps_append pre post hall
  rw [he] at hr
  have h := CutWindows.fresh_version_read_adds_to_width S window reader tail p.outputs
    hr (collectOutputs_props p.outputs hcol).2.1 ha hd hs
  rw [← he] at h
  unfold opsReadsAbove exitReadsAbove
  rw [hp, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  omega

end Matmul4x4.Proofs.RankLossResult
