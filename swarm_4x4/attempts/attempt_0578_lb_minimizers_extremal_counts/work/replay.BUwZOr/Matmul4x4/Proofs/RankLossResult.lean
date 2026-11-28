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

/-- The suffix read floor uses the same dual and cut as any additional
structural restriction imposed on the rank-loss boundary. -/
theorem fixed_cut_reads (p : Program) (S : Nat) (pre tail : List Inst) (i : Inst)
    {m next f : Mem} {c c' cf : Nat}
    (hr : runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c))
    (hs : stepInst m c i = some (next,c'))
    (ht : runOps next c' tail = some (f,cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4,p.cost))
    (hfull : ∀ x : Fin 32, InSpan linXorMod (pureReads m (i :: tail)) (unitVec x))
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (hadd : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y))
    (hkill : ∀ x ∈ pureReads next tail, dual x = false)
    (hunit : ∃ u, dual (unitVec u) = true) :
    35 - S ≤ countGt S (allSrcs (i :: tail)) + exitReadsAbove S p := by
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz hunit
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hout := (collectOutputs_props p.outputs hcol).2.1
  let proj := rankLossProjection dual coord
  let seeds := [proj ((memGet next (instDst i)).getD [])]
  have hg := Matmul4x4.Proofs.RankLossGates.single_seed_gate dual coord hz hadd i tail hs hd hkill
  have hcut := certified_suffix_reads p (i :: tail) S 36 proj
    (rankLossProjection_add dual coord hadd) (rankLossProjection_sub dual coord hadd)
    seeds hrpost hout hg witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      exact witnesses_span p hcol dual coord row col hcols _ hfull gs
        (pure_read_ports dual hz coord hrpost gs hreads) hfinal)
  simp only [seeds, List.length_cons, List.length_nil] at hcut
  omega


theorem rank_loss_reads (p : Program) (hv : ValidMatmul4x4 p) (S : Nat) :
    35 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hcol,hfull,u,hu⟩ :=
    Matmul4x4.Proofs.RankLossBoundary.boundary p hv
  obtain ⟨dual,hz,hadd,hkill,hunit⟩ :=
    Matmul4x4.Proofs.SuffixSeparator.separate_unit _ u hu
  have hcut := fixed_cut_reads p S pre tail i hr hs ht hcol hfull dual hz hadd hkill ⟨u,hunit⟩
  have htotal : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, Matmul4x4.Proofs.CutwidthM1.sumList_ops_eq_countGt_allSrcs,
        Matmul4x4.Proofs.CutwidthM1.sumList_ops_eq_countGt_allSrcs]
  omega

end Matmul4x4.Proofs.RankLossResult
