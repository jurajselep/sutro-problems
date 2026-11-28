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
theorem rank_loss_port_certificate (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre i tail m c next c' f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧ runOps next c' tail = some (f,cf) ∧
      (∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      ∃ (project : Poly → Nat → Bool) (seeds : List (Nat → Bool)),
        seeds.length ≤ (if isMulInst i then 1 else 0) ∧
        (∀ x y, project (polyAdd x y) = portSpace.add (project x) (project y)) ∧
        (∀ x y, project (polySub x y) = portSpace.add (project x) (project y)) ∧
        (∀ front j rest m₁ m₂ c₁ c₂, i :: tail = front ++ j :: rest →
          runOps m c front = some (m₁,c₁) →
          stepInst m₁ c₁ j = some (m₂,c₂) → MulPorts project seeds j m₁ m₂) ∧
        (∀ gs : List (Nat → Bool),
          (∀ a ∈ p.outputs, ∀ v, memGet f a = some v → InSpan portSpace gs (project v)) →
          (∀ front j rest m₁ c₁ a v, i :: tail = front ++ j :: rest →
            runOps m c front = some (m₁,c₁) →
            a ∈ instSrcs j → memGet m₁ a = some v → InSpan portSpace gs (project v)) →
          ∀ w ∈ witnesses, InSpan portSpace gs w) := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hcol,hfull,u,hu⟩ :=
    Matmul4x4.Proofs.RankLossBoundary.boundary p hv
  obtain ⟨dual,hz,hadd,hkill,hunit⟩ :=
    Matmul4x4.Proofs.SuffixSeparator.separate_unit _ u hu
  obtain ⟨row,col,coord,hcols⟩ := four_contracted_outputs dual hz ⟨u,hunit⟩
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hd := runOps_preserves_validDeg pre hr
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  let proj := rankLossProjection dual coord
  let seeds := if isMulInst i then [proj ((memGet next (instDst i)).getD [])] else []
  have hg : ∀ pre j rest m₁ m₂ c₁ c₂, i :: tail = pre ++ j :: rest →
      runOps m c pre = some (m₁,c₁) → stepInst m₁ c₁ j = some (m₂,c₂) →
      MulPorts proj seeds j m₁ m₂ := by
    intro front j rest before after cb ca split run step
    by_cases mul : isMulInst i = true
    · simpa [seeds, mul] using
        (RankLossGates.single_seed_gate dual coord hz hadd i tail hs hd hkill
          front j rest before after cb ca split run step)
    · intro hj v hv
      cases front with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at split
        exact False.elim (mul (split.1 ▸ hj))
      | cons head front =>
        simp only [List.cons_append, List.cons.injEq] at split
        obtain ⟨rfl, ht'⟩ := split
        simp only [runOps, hs] at run
        have degrees := runOps_preserves_validDeg front run (stepInst_preserves_validDeg hd hs)
        cases j with
        | mul d s t =>
          have zero := RankLossGates.product_projects_zero dual coord hz hadd degrees step
            (fun a w ha hw hq => hkill _ (ht' ▸ SuffixTrace.read_mem front rest run step ha hw hq)) hv
          change InSpan portSpace seeds (rankLossProjection dual coord v)
          rw [zero]
          exact inSpan_zero portSpace _ 
        | add | sub | copy => contradiction
  refine ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,⟨u,hu⟩,
    proj,seeds,?_,rankLossProjection_add dual coord hadd,rankLossProjection_sub dual coord hadd,hg,?_⟩
  · cases hi : isMulInst i <;> simp [seeds,hi]
  · intro gs hfinal hreads
    exact witnesses_span p hcol dual coord row col hcols _ hfull gs
      (pure_read_ports dual hz coord hrpost gs hreads) hfinal

theorem rank_loss_live_with_pivot (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre i tail m c next c' f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧ runOps next c' tail = some (f,cf) ∧
      (∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      36 ≤ (liveTau (i :: tail) p.outputs).length + (if isMulInst i then 1 else 0) := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,hmiss,proj,seeds,hlen,hadd,hsub,hg,hcert⟩ :=
    rank_loss_port_certificate p hv
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  have hcut := certified_suffix_live p (i :: tail) 36 proj hadd hsub seeds hrpost hg
    witnesses witnesses_len witnesses_pivot hcert
  exact ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,hmiss,by omega⟩

theorem rank_loss_live (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre i tail m c next c' f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (p.inputs.zip (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,c') ∧ runOps next c' tail = some (f,cf) ∧
      (∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      35 ≤ (liveTau (i :: tail) p.outputs).length := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,hmiss,width⟩ :=
    rank_loss_live_with_pivot p hv
  exact ⟨pre,i,tail,m,c,next,c',f,cf,hp,hr,hs,ht,hfull,hmiss,by split at width <;> omega⟩

theorem rank_loss_reads (p : Program) (hv : ValidMatmul4x4 p) (S : Nat) :
    35 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨pre,i,tail,m,c,next,c',f,cf,hp,_,hs,ht,_,_,live⟩ := rank_loss_live p hv
  have hrpost : runOps m c (i :: tail) = some (f,cf) := by
    simpa only [runOps,hs] using ht
  obtain ⟨_, _, _, _, _, _, hcol⟩ := unpack_valid p hv
  have hout := (collectOutputs_props p.outputs hcol).2.1
  have hcut := suffix_exit_reads_ge S p (i :: tail) hrpost hout
  have htotal : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs (i :: tail)) := by
    simp only [opsReadsAbove, hp, sumList_append, sumList_ops_eq_countGt_allSrcs]
  omega

end Matmul4x4.Proofs.RankLossResult
