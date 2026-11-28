import Matmul4x4.Proofs.SuffixTrace

namespace Matmul4x4.Proofs.CutProductSplit

open Matmul4x4.Spec Algebra FourUse SuffixTrace SpaceTime Pigeonhole TierDecomp

/-- The exact essential collector retains the same suffix occurrences at a cut.
Prefix slots are still selected against the original output liveness. -/
theorem exact_split (pre post : List Inst) (outs : List Nat)
    {m n : Mem} {c cn : Nat} (run : runOps m c pre = some (n,cn))
    (degrees : ∀ a v, memGet m a = some v → ValidDeg v) :
    ∃ front, collectEssMulWedgesExact m (pre ++ post) outs =
      front ++ collectEssMulWedgesExact n post outs ∧ front.length ≤ pre.length ∧
      ∀ w ∈ front, w.1 ∈ pureReads m pre ∧ w.2 ∈ pureReads m pre := by
  classical
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨[], rfl, by simp, by simp⟩
  | cons i pre ih =>
    simp only [runOps] at run
    cases hs : stepInst m c i with
    | none => simp [hs] at run
    | some pair =>
      obtain ⟨next,k⟩ := pair
      rw [hs] at run
      obtain ⟨front, eq, length, pure⟩ := ih run (stepInst_preserves_validDeg degrees hs)
      obtain ⟨_,hs0⟩ := stepInst_zero_of_some hs
      have skip : ∀ w ∈ front, w.1 ∈ pureReads m (i :: pre) ∧
          w.2 ∈ pureReads m (i :: pre) := by
        intro w hw
        rw [pureReads_cons hs]
        exact ⟨List.mem_append_right _ (pure w hw).1, List.mem_append_right _ (pure w hw).2⟩
      cases i with
      | add | sub | copy =>
        exact ⟨front, by simpa only [List.cons_append, collectEssMulWedgesExact, hs0] using eq,
          by simp; omega, skip⟩
      | mul d a b =>
        obtain ⟨x,y,z,hx,hy,hprod,rfl⟩ := stepInst_mul_inv hs
        simp only [List.cons_append, collectEssMulWedgesExact, hs0, hx, hy,
          memGet_memSet_eq]
        split
        · rename_i hused
          refine ⟨(lOfPoly x,lOfPoly y) :: front, by rw [eq]; rfl, by simp; omega, ?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · rw [pureReads_cons hs]
            obtain ⟨_,_,_,hq⟩ := polyMulChecked_props
              (degrees a x hx) (degrees b y hy) hprod
            obtain ⟨hqx,hqy⟩ := hq (@of_decide_eq_true _ _ hused).2
            exact ⟨List.mem_append_left _ (stepPure_mem (by simp [instSrcs]) hx hqx),
              List.mem_append_left _ (stepPure_mem (by simp [instSrcs]) hy hqy)⟩
          · exact skip w hw
        · exact ⟨front, eq, by simp; omega, skip⟩

end Matmul4x4.Proofs.CutProductSplit
