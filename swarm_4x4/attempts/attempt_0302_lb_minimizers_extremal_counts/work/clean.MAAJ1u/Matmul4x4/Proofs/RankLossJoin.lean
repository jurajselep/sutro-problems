import Matmul4x4.Proofs.NestedExitReserve
import Matmul4x4.Proofs.SquareCut

namespace Matmul4x4.Proofs.RankLossJoin

open Spec Algebra Pigeonhole TierDecomp SpaceTime FourUse SuffixTrace CutwidthM1 LoomisWhitney

/-- The functional separates the head product from the clean demands, tail products,
    and final outputs of this particular execution. -/
structure Separator (p : Program) (head : Inst) (tail : List Inst)
    (m next f : Mem) (c cn : Nat) where
  dual : LinVec → Bool
  zero : dual vZero = false
  add : ∀ x y, dual (vAdd x y) = bxor (dual x) (dual y)
  nonzero : ∃ u, dual (unitVec u) = true
  kill : ∀ x ∈ pureReads next tail, dual x = false
  extra : Poly → Bool
  extraAdd : ∀ x y, extra (polyAdd x y) = bxor (extra x) (extra y)
  extraSub : ∀ x y, extra (polySub x y) = bxor (extra x) (extra y)
  seed : extra ((memGet next (instDst head)).getD []) = true
  tailProducts : ∀ pre i rest m₁ m₂ c₁ c₂, tail = pre ++ i :: rest →
    runOps next cn pre = some (m₁,c₁) → stepInst m₁ c₁ i = some (m₂,c₂) →
    isMulInst i = true → ∀ v, memGet m₂ (instDst i) = some v → extra v = false
  clean : List LinVec
  full : ∀ u, InSpan linXorMod clean (unitVec u)
  sources : ∀ u ∈ clean, ∃ pre i rest m₁ c₁ a v,
    head :: tail = pre ++ i :: rest ∧ runOps m c pre = some (m₁,c₁) ∧
    a ∈ instSrcs i ∧ memGet m₁ a = some v ∧ qOfPoly v = qZero ∧
    extra v = false ∧ lOfPoly v = u
  outputs : ∀ a ∈ p.outputs, ∀ v, memGet f a = some v → extra v = false

/-- The 25-cell equality case has at most two high exits and a critical
    multiplication that admits no separating functional on the same suffix. -/
theorem tight_cut (p : Program) (valid : ValidMatmul4x4 p)
    (budget : opsReadsAbove 25 p + exitReadsAbove 25 p ≤ 10) :
    exitReadsAbove 25 p ≤ 2 ∧
    ∃ pre i tail m c next cn f cf,
      p.ops = pre ++ i :: tail ∧
      runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (m,c) ∧
      stepInst m c i = some (next,cn) ∧ runOps next cn tail = some (f,cf) ∧
      (∀ u, InSpan linXorMod (pureReads m (i :: tail)) (unitVec u)) ∧
      (∃ u, ¬ InSpan linXorMod (pureReads next tail) (unitVec u)) ∧
      (liveTau (i :: tail) p.outputs).length = 35 ∧
      ¬ Nonempty (Separator p i tail m next f c cn) := by
  refine ⟨NestedExitReserve.exit_reserve p valid budget, ?_⟩
  obtain ⟨pre,i,tail,m,c,next,cn,f,cf,hops,hpre,hstep,htail,hfull,hmiss,hwidth,_,_,_,_,_,_,_,_,_⟩ :=
    EvictionCharge.tight_boundary p valid 25 (by decide) budget
  refine ⟨pre,i,tail,m,c,next,cn,f,cf,hops,hpre,hstep,htail,hfull,hmiss,hwidth,?_⟩
  rintro ⟨s⟩
  obtain ⟨_,_,_,final,finalCost,hrun,hcol⟩ := unpack_valid p valid
  rw [hops] at hrun
  have hpost : runOps m c (i :: tail) = some (f,cf) := by simpa [runOps,hstep] using htail
  obtain ⟨m',c',hpre',hpost'⟩ := runOps_append pre (i :: tail) hrun
  rw [hpre, Option.some.injEq, Prod.mk.injEq] at hpre'
  obtain ⟨rfl,rfl⟩ := hpre'
  rw [hpost, Option.some.injEq, Prod.mk.injEq] at hpost'
  obtain ⟨rfl,rfl⟩ := hpost'
  have hdeg := runOps_preserves_validDeg pre hpre
    (fun a v h => (initMem_validDeg_and_qZero p.inputs a v h).1)
  have hmore := SquareCut.reads_of_critical_separator p 25 s.dual s.zero s.add s.nonzero
    s.extra s.extraAdd s.extraSub i tail hstep htail hdeg hcol s.clean s.full s.kill
    s.seed s.tailProducts s.sources s.outputs
  have hcount : opsReadsAbove 25 p =
      countGt 25 (allSrcs pre) + countGt 25 (allSrcs (i :: tail)) := by
    unfold opsReadsAbove
    rw [hops, sumList_append, sumList_ops_eq_countGt_allSrcs, sumList_ops_eq_countGt_allSrcs]
  omega

end Matmul4x4.Proofs.RankLossJoin
