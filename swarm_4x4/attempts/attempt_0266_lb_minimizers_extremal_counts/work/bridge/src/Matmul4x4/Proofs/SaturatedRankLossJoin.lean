import Matmul4x4.Proofs.QuadraticLifetime
import Matmul4x4.Proofs.DisplacedDemand

namespace Matmul4x4.Proofs.SaturatedRankLossJoin

open Matmul4x4.Spec Pigeonhole TierDecomp Algebra SpaceTime FourUse
open LoomisWhitney CutwidthM1 QuadraticLifetime

/-- The rank-loss cut fixes the boundary for both the pre-cut and suffix charges. -/
theorem charges (p : Program) (pre : List Inst) (i : Inst) (tail : List Inst)
    {m next f : Mem} {c cn cf : Nat}
    (hops : p.ops = pre ++ i :: tail)
    (hs : stepInst m c i = some (next, cn))
    (ht : runOps next cn tail = some (f, cf))
    (hcol : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hfull : ∀ u, InSpan linXorMod (SuffixTrace.pureReads m (i :: tail)) (unitVec u))
    (hmiss : ∃ u, ¬ InSpan linXorMod (SuffixTrace.pureReads next tail) (unitVec u))
    (hcap : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    countGt 25 (allSrcs pre) = 0 ∧
    countGt 25 (allSrcs (i :: tail) ++ p.outputs) = 10 ∧
    (liveTau (i :: tail) p.outputs).length = 35 ∧
    ∀ (u v : Fin 32) (d : Nat), d ∈ p.outputs → component u v f d = true →
      (retained u v m (i :: tail) d = true ∧
        ∃ a, component u v m a = true ∧ cutRead (i :: tail) d a ∧
          (25 < a → (allSrcs (i :: tail) ++ p.outputs).count a = 1)) ∨
      (retained u v m (i :: tail) d = false ∧
        production u v m c (i :: tail) d (fun a => a ≤ 25)) := by
  have hwidth := RankLossResult.rank_loss_suffix_width p i tail hs ht hcol hd hfull hmiss
  have hpost : runOps m c (i :: tail) = some (f, cf) := by simpa only [runOps, hs] using ht
  have hpos := (collectOutputs_props p.outputs hcol).2.1
  have hwidthCharge := suffix_exit_reads_ge 25 p (i :: tail) hpost hpos
  have hsplit : opsReadsAbove 25 p =
      countGt 25 (allSrcs pre) + countGt 25 (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hops, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  have hsum : countGt 25 (allSrcs (i :: tail) ++ p.outputs) =
      countGt 25 (allSrcs (i :: tail)) + exitReadsAbove 25 p := countGt_append _ _ _
  have hreads : countGt 25 (allSrcs (i :: tail) ++ p.outputs) = 10 := by omega
  exact ⟨by omega, hreads, by omega,
    fun u v d ho hout => width35_branch u v (i :: tail) p.outputs hpost d ho hout
      hwidth hpos (by omega)⟩

/-- Any subinterval of that same prefix is subject to the eviction lemma. -/
theorem no_separated_recovery
    (p : Program) (earlier pre : List Inst) (i : Inst) (tail : List Inst)
    {m mid : Mem} {c cm target : Nat} {v : Poly}
    (hp : runOps m c pre = some (mid, cm))
    (hd : ∀ a w, memGet m a = some w → ValidDeg w)
    (hzero : countGt 25 (allSrcs (earlier ++ pre)) = 0)
    (dual : LinVec → Bool) (hz : dual vZero = false)
    (hadd : ∀ x y, dual (vAdd x y) = (dual x ^^ dual y))
    (htarget : target ∈ DisplacedDemand.demand p.outputs (i :: tail)) (hsmall : target ≤ 25)
    (hv : memGet mid target = some v)
    (hcheap : ∀ a ∈ DisplacedDemand.demand p.outputs (pre ++ i :: tail), a ≤ 25 →
      ∀ w, memGet m a = some w → dual (lOfPoly w) = false) :
    dual (lOfPoly v) = false := by
  cases he : dual (lOfPoly v)
  · rfl
  · have charge := DisplacedDemand.separated_recovery_charge dual hz hadd p.outputs 25
      pre (i :: tail) hp hd htarget hsmall hv he hcheap
    rw [allSrcs_append, countGt_append] at hzero charge
    omega

end Matmul4x4.Proofs.SaturatedRankLossJoin
