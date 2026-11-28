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

/-- The linear support of all suffix operand reads comes from old values
that are read before their first overwrite. Exit-only cells supply no directions. -/
noncomputable def linearResidents (m : Mem) (post : List Inst) : List Nat := by
  classical
  exact (dedupNat (readBeforeWrite post)).filter
    (fun a => decide (lOfPoly ((memGet m a).getD []) ≠ vZero))

private theorem linear_residency {post : List Inst} {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f,cf))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (hfull : ∀ i : Fin 32, InSpan linXorMod (pureReads m post) (unitVec i)) :
    32 ≤ (linearResidents m post).length := by
  classical
  let project := fun v => linearPorts (lOfPoly v)
  let gs := (linearResidents m post).map (fun a => project ((memGet m a).getD []))
  obtain ⟨_, hreads⟩ := DependencyPaths.replay_ports project
    (by intro x y; simp [project, lOfPoly_polyAdd, linearPorts_add])
    (by intro x y; simp [project, lOfPoly_polySub, linearPorts_add]) [] gs
    (by simp) post [] hr (by
      intro pre i rest m₁ m₂ c₁ c₂ _ hp hs hmul v hv
      cases i with
      | mul d s t =>
        obtain ⟨x,y,z,hx,hy,hprod,rfl⟩ := stepInst_mul_inv hs
        have hd₁ := runOps_preserves_validDeg pre hp hd
        have hl := (polyMulChecked_props (hd₁ _ _ hx) (hd₁ _ _ hy) hprod).2.1
        simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hv
        subst v
        simpa [project, hl, linearPorts_zero] using inSpan_zero DependencyPaths.portSpace []
      | add | sub | copy => contradiction) (by
      intro a ha v hv
      have hread : a ∈ readBeforeWrite post := by simpa [liveAt] using ha
      by_cases hz : lOfPoly v = vZero
      · simpa [project, hz, linearPorts_zero] using inSpan_zero DependencyPaths.portSpace gs
      · apply inSpan_mem DependencyPaths.portSpace gs
        apply List.mem_map.mpr
        refine ⟨a, ?_, by simp [hv]⟩
        exact mem_filter_of _ ((mem_dedupNat _).mpr hread) (by simp [hv, hz]))
  have hspan (u : LinVec) (hu : u ∈ pureReads m post) :
      InSpan DependencyPaths.portSpace gs (linearPorts u) := by
    obtain ⟨pre,i,rest,m₁,c₁,a,v,he,hp,ha,hv,_,rfl⟩ := reads_source hr hu
    exact hreads pre i rest m₁ c₁ a v he hp ha hv
  let piv := fun i : Fin 32 => linearPorts (unitVec i)
  let units := (finList 32).map piv
  have hlen : units.length = 32 := by simp [units, length_finList]
  have hpiv (i j : Nat) (hi : i < units.length) (hj : j < units.length) :
      nthDef DependencyPaths.portSpace.zero units i j = (i == j) := by
    rw [hlen] at hi hj
    rw [show nthDef DependencyPaths.portSpace.zero units i = piv ⟨i,hi⟩ from
      nthDef_finList_map DependencyPaths.portSpace.zero piv ⟨i,hi⟩]
    simp only [piv, linearPorts, hj, dite_true, unitVec]
    by_cases h : i = j
    · subst j; simp
    · have hn : (⟨i,hi⟩ : Fin 32) ≠ ⟨j,hj⟩ := fun he => h (congrArg Fin.val he)
      first | rw [beq_false_of_ne' hn, beq_false_of_ne' h] | rw [beq_false_of_ne' (Ne.symm hn), beq_false_of_ne' h]
  have hdim := pivots_le_length DependencyPaths.portSpace gs units (fun j v => v j)
    (fun _ => rfl) (fun _ _ _ => rfl) hpiv (by
      intro w hw
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      obtain ⟨mask, _, hm⟩ := hfull i
      change InSpan DependencyPaths.portSpace gs (linearPorts (unitVec i))
      rw [← hm]
      exact linearPorts_comb_span gs _ hspan mask)
  simpa [hlen, gs] using hdim

/-- At the last boundary where pure suffix reads still span all input units,
the linear and contracted quadratic output pivots share the same cut memory. -/
theorem rank_loss_width (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ pre post m c f cf, p.ops = pre ++ post ∧ runOps m c post = some (f,cf) ∧
      collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost) ∧
      35 ≤ (liveTau post p.outputs).length ∧ 32 ≤ (linearResidents m post).length := by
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
  let seeds := [proj ((memGet next (instDst i)).getD [])]
  have hg := Matmul4x4.Proofs.RankLossGates.single_seed_gate dual coord hz hadd i tail hs hd hkill
  have hcut := certified_suffix_width p (i :: tail) 36 proj
    (rankLossProjection_add dual coord hadd) (rankLossProjection_sub dual coord hadd)
    seeds hrpost hg witnesses witnesses_len witnesses_pivot (by
      intro gs hfinal hreads
      exact witnesses_span p hcol dual coord row col hcols _ hfull gs
        (pure_read_ports dual hz coord hrpost gs hreads) hfinal)
  exact ⟨pre, i :: tail, m, c, f, cf, hp, hrpost, hcol, by simpa [seeds] using hcut, linear_residency hrpost hd hfull⟩

theorem rank_loss_reads (p : Program) (hv : ValidMatmul4x4 p) (S : Nat) :
    35 - S ≤ opsReadsAbove S p + exitReadsAbove S p := by
  obtain ⟨pre,post,m,c,f,cf,hp,hrpost,_,hwidth,_⟩ := rank_loss_width p hv
  obtain ⟨_, _, _, _, _, _, hcol⟩ := unpack_valid p hv
  have hout := (collectOutputs_props p.outputs hcol).2.1
  have hcut := suffix_exit_reads_ge S p post hrpost hout
  have htotal : opsReadsAbove S p = countGt S (allSrcs pre) + countGt S (allSrcs post) := by
    unfold opsReadsAbove
    rw [hp, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  omega

end Matmul4x4.Proofs.RankLossResult
