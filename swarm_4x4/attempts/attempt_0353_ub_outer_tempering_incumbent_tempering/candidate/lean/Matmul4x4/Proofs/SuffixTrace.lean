import Matmul4x4.Proofs.FourUse

namespace Matmul4x4.Proofs.SuffixTrace

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse

noncomputable def stepPure (m : Mem) (i : Inst) : List LinVec := by
  classical
  exact (instSrcs i).filterMap fun a => do
    let v ← memGet m a
    if qOfPoly v = qZero then some (lOfPoly v) else none

noncomputable def pureReads (m : Mem) : List Inst → List LinVec
  | [] => []
  | i :: rest => match stepInst m 0 i with
    | none => []
    | some (next, _) => stepPure m i ++ pureReads next rest

theorem stepPure_mem {m : Mem} {i : Inst} {a : Nat} {v : Poly}
    (ha : a ∈ instSrcs i) (hv : memGet m a = some v) (hq : qOfPoly v = qZero) :
    lOfPoly v ∈ stepPure m i := by
  classical
  exact List.mem_filterMap.mpr ⟨a, ha, by simp [hv, hq]⟩

theorem stepPure_iff {m : Mem} {i : Inst} {u : LinVec} :
    u ∈ stepPure m i ↔ ∃ a v, a ∈ instSrcs i ∧ memGet m a = some v ∧
      qOfPoly v = qZero ∧ lOfPoly v = u := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := List.mem_filterMap.mp h
    cases hv : memGet m a with
    | none => simp [hv] at he
    | some v =>
      by_cases hq : qOfPoly v = qZero
      · exact ⟨a, v, ha, hv, hq, by simpa [hv, hq] using he⟩
      · simp [hv, hq] at he
  · rintro ⟨a, v, ha, hv, hq, rfl⟩
    exact stepPure_mem ha hv hq

theorem pureReads_cons {m next : Mem} {i : Inst} {c c' : Nat}
    (hs : stepInst m c i = some (next, c')) (rest : List Inst) :
    pureReads m (i :: rest) = stepPure m i ++ pureReads next rest := by
  obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
  simp [pureReads, hs0]

theorem read_mem (pre : List Inst) {m m₁ m₂ : Mem} {c c₁ c₂ : Nat} {i : Inst} (rest : List Inst)
    (hp : runOps m c pre = some (m₁,c₁)) (hs : stepInst m₁ c₁ i = some (m₂,c₂))
    {a : Nat} {v : Poly} (ha : a ∈ instSrcs i) (hv : memGet m₁ a = some v)
    (hq : qOfPoly v = qZero) : lOfPoly v ∈ pureReads m (pre ++ i :: rest) := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    rw [List.nil_append, pureReads_cons hs]
    exact List.mem_append_left _ (stepPure_mem ha hv hq)
  | cons h t ih =>
    unfold runOps at hp
    cases hstep : stepInst m c h with
    | none => simp [hstep] at hp
    | some state =>
      obtain ⟨m', c'⟩ := state
      simp only [hstep] at hp
      rw [List.cons_append, pureReads_cons hstep]
      exact List.mem_append_right _ (ih hp)

theorem reads_source {m f : Mem} {c cf : Nat} {post : List Inst}
    (hr : runOps m c post = some (f,cf)) {u : LinVec} (hu : u ∈ pureReads m post) :
    ∃ pre i rest m₁ c₁ a v, post = pre ++ i :: rest ∧ runOps m c pre = some (m₁,c₁) ∧
      a ∈ instSrcs i ∧ memGet m₁ a = some v ∧ qOfPoly v = qZero ∧ lOfPoly v = u := by
  induction post generalizing m c with
  | nil => simp [pureReads] at hu
  | cons i tail ih =>
    unfold runOps at hr
    cases hs : stepInst m c i with
    | none => simp [hs] at hr
    | some state =>
      obtain ⟨m', c'⟩ := state
      simp only [hs] at hr
      rw [pureReads_cons hs] at hu
      rcases List.mem_append.mp hu with hh | ht
      · obtain ⟨a,v,ha,hv,hq,hl⟩ := stepPure_iff.mp hh
        exact ⟨[],i,tail,m,c,a,v,rfl,rfl,ha,hv,hq,hl⟩
      · obtain ⟨pre,k,rest,m₁,c₁,a,v,he,hp,ha,hv,hq,hl⟩ := ih hr ht
        exact ⟨i::pre,k,rest,m₁,c₁,a,v,by simp [he],by simpa only [runOps,hs] using hp,ha,hv,hq,hl⟩

end Matmul4x4.Proofs.SuffixTrace
