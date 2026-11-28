import Matmul4x4.Proofs.SquareCut

open Matmul4x4 Spec Proofs Pigeonhole Algebra SpaceTime TierDecomp FourUse
open LoomisWhitney CutwidthM1 DependencyPaths RankLossPivots SuffixTrace SquareCut

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private def fixture : Program := ⟨[3,8,9,14,4,17,21,28,2,12,23,39,7,13,22,29,1,5,10,6,26,19,18,11,20,24,37,27,32,31,30,38], [
  .mul 40 1 3,
  .mul 25 1 2,
  .mul 15 1 7,
  .mul 60 1 1,
  .add 61 1 4,
  .mul 16 1 61,
  .sub 16 16 60,
  .copy 1 5,
  .mul 41 1 3,
  .mul 5 1 7,
  .mul 33 1 4,
  .mul 42 1 2,
  .copy 1 10,
  .mul 34 1 4,
  .mul 35 1 2,
  .mul 36 1 3,
  .mul 10 1 7,
  .copy 1 6,
  .mul 6 1 2,
  .mul 2 1 3,
  .mul 3 1 4,
  .mul 7 1 7,
  .copy 1 11,
  .mul 4 1 8,
  .add 11 2 4,
  .copy 2 17,
  .mul 4 1 2,
  .add 17 3 4,
  .copy 3 12,
  .mul 4 1 3,
  .add 12 6 4,
  .copy 4 13,
  .mul 1 1 4,
  .add 6 7 1,
  .copy 1 18,
  .mul 43 1 3,
  .mul 13 1 2,
  .mul 18 1 8,
  .mul 1 1 4,
  .add 7 10 1,
  .copy 1 19,
  .mul 10 1 3,
  .mul 19 1 8,
  .mul 44 1 2,
  .mul 1 1 4,
  .add 5 5 1,
  .copy 1 26,
  .mul 2 1 2,
  .add 2 16 2,
  .mul 16 1 3,
  .mul 3 1 8,
  .mul 1 1 4,
  .add 8 15 1,
  .copy 1 20,
  .mul 4 1 9,
  .add 20 3 4,
  .copy 3 21,
  .mul 4 1 3,
  .add 21 2 4,
  .copy 2 22,
  .mul 4 1 2,
  .add 22 8 4,
  .copy 4 23,
  .mul 1 1 4,
  .add 1 16 1,
  .add 23 25 1,
  .copy 1 24,
  .mul 15 1 3,
  .mul 24 1 4,
  .mul 8 1 9,
  .mul 1 1 2,
  .add 26 5 1,
  .copy 1 37,
  .mul 5 1 9,
  .mul 25 1 3,
  .mul 16 1 4,
  .mul 1 1 2,
  .add 7 7 1,
  .copy 1 27,
  .mul 4 1 4,
  .mul 3 1 3,
  .mul 9 1 9,
  .mul 1 1 2,
  .copy 2 38,
  .add 6 6 1,
  .mul 1 2 14,
  .add 1 9 1,
  .add 11 11 1,
  .copy 1 28,
  .copy 9 1,
  .mul 1 2 1,
  .add 1 3 1,
  .add 17 17 1,
  .copy 3 39,
  .mul 1 2 3,
  .add 1 4 1,
  .add 12 12 1,
  .copy 4 29,
  .mul 1 2 4,
  .copy 2 30,
  .add 6 6 1,
  .mul 1 2 14,
  .add 1 18 1,
  .add 1 5 1,
  .add 5 36 1,
  .mul 1 2 9,
  .add 1 25 1,
  .add 1 13 1,
  .add 13 34 1,
  .mul 1 2 4,
  .add 7 7 1,
  .mul 1 2 3,
  .copy 2 31,
  .add 1 43 1,
  .add 1 16 1,
  .add 16 35 1,
  .mul 1 2 9,
  .add 1 33 1,
  .add 1 15 1,
  .add 15 44 1,
  .mul 1 2 14,
  .add 1 19 1,
  .add 1 41 1,
  .add 8 8 1,
  .mul 1 2 3,
  .add 1 10 1,
  .add 1 24 1,
  .add 10 42 1,
  .mul 1 2 4,
  .add 2 26 1,
  .copy 1 32,
  .mul 3 1 3,
  .mul 9 1 9,
  .add 9 21 9,
  .mul 4 1 4,
  .mul 1 1 14,
  .add 1 20 1,
  .add 3 23 3,
  .add 1 40 1,
  .add 4 22 4
], [1,8,5,11,9,15,13,17,3,10,16,12,4,2,7,6]⟩

private def initial : Mem := List.zip fixture.inputs (symbolicInputs 4)
private def pre := fixture.ops.take 5
private def post := fixture.ops.drop 5
private def tail := post.drop 1
private def cut := (runOps initial 0 pre).getD ([],0)
private def next := (stepInst cut.1 cut.2 (.mul 16 1 61)).getD ([],0)
private def finalState := (runOps next.1 next.2 tail).getD ([],0)
private def locations : List (Nat × Nat) := [(3, 3), (18, 8), (49, 9), (80, 14), (5, 4), (20, 17), (51, 21), (83, 28), (6, 2), (23, 12), (57, 23), (88, 39), (4, 7), (26, 13), (54, 22), (92, 29), (0, 1), (2, 5), (7, 10), (12, 6), (41, 26), (35, 19), (29, 18), (17, 11), (48, 20), (61, 24), (67, 37), (73, 27), (125, 32), (107, 31), (94, 30), (78, 38)]

private def readZeros (k : Nat) (m : Mem) (c : Nat) : List Inst → Bool
  | [] => true
  | i :: rest => match stepInst m c i with
    | none => false
    | some (next,cn) =>
      (instSrcs i).all (fun a => !(coeffMod2 [k] ((memGet m a).getD []))) &&
        readZeros k next cn rest

private theorem readZeros_sound {k : Nat} {m m₁ : Mem} {c c₁ : Nat}
    {pre : List Inst} {i : Inst} {rest : List Inst} {a : Nat} {v : Poly}
    (h : readZeros k m c (pre ++ i :: rest) = true)
    (hp : runOps m c pre = some (m₁,c₁)) (ha : a ∈ instSrcs i)
    (hv : memGet m₁ a = some v) : coeffMod2 [k] v = false := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl,rfl⟩ := hp
    simp only [List.nil_append, readZeros] at h
    split at h
    · contradiction
    · have hit := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 a ha
      simpa [hv] using hit
  | cons j pre ih =>
    cases hs : stepInst m c j with
    | none => simp [runOps, hs] at hp
    | some state =>
      obtain ⟨n,cn⟩ := state
      simp only [List.cons_append, readZeros, hs] at h
      simp only [runOps, hs] at hp
      exact ih (Bool.and_eq_true_iff.mp h).2 hp

private def splitPoint (u : Fin 32) := locations[u.val]?.getD (0,0)

private def location_valid (u : Fin 32) : Prop :=
    let idx := (splitPoint u).1
    let a := (splitPoint u).2
    idx < post.length ∧
    a ∈ instSrcs (post[idx]?.getD (.copy 0 0)) ∧
    (match runOps cut.1 cut.2 (post.take idx) with
      | none => false
      | some (m,_) => memGet m a == some [([u.val], 1)]) = true

private instance (u : Fin 32) : Decidable (location_valid u) := by
  unfold location_valid
  infer_instance

private theorem locations_ok : ∀ u : Fin 32, location_valid u := by decide

private theorem symbol_linear (u : Fin 32) : lOfPoly [([u.val],1)] = unitVec u := by
  funext j
  simp [lOfPoly, unitVec, intOdd, bxor_false, BEq.comm]
  rfl

private theorem symbol_quad (u : Fin 32) : qOfPoly [([u.val],1)] = qZero := by
  apply qOfPoly_eq_zero_of_maxDeg_le_one
  exact Nat.le_refl 1

theorem square_fixture_reads :
    11 ≤ countGt 25 (allSrcs post) + exitReadsAbove 25 fixture := by
  change 36 - 25 ≤ countGt 25 (allSrcs (.mul 16 1 61 :: tail)) + exitReadsAbove 25 fixture
  let basis := (finList 32).map unitVec
  refine reads_of_coordinate_square fixture 25 16 16 1 61 tail
    (m := cut.1) (next := next.1) (f := finalState.1)
    (c := cut.2) (cn := next.2) (cf := finalState.2)
    (by rfl) (by rfl) ?_ (by rfl) basis ?_ ?_ ?_ ?_ ?_
  · exact runOps_preserves_validDeg pre (mem := initial) (cost := 0)
      (finalMem := cut.1) (finalCost := cut.2) (by rfl)
      (fun a v h => (initMem_validDeg_and_qZero fixture.inputs a v h).1)
  · intro u
    exact inSpan_mem linXorMod _ (List.mem_map.mpr ⟨u, mem_finList u, rfl⟩)
  · intro u hu
    obtain ⟨p,i,r,m,c,a,v,he,hp,ha,hv,_,rfl⟩ :=
      reads_source (m := next.1) (f := finalState.1) (c := next.2)
        (cf := finalState.2) (post := tail) (by rfl) hu
    have hz : readZeros 16 next.1 next.2 tail = true := by decide
    rw [he] at hz
    exact readZeros_sound hz hp ha hv
  · intro a v ha hv
    have he : a = 1 ∨ a = 61 := by simpa [instSrcs] using ha
    have h : (memGet cut.1 a).map (fun w => lOfPoly w 16) = some true := by
      rcases he with rfl | rfl <;> rfl
    rw [hv] at h
    exact Option.some.inj h
  · intro u hu
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨hj,ha,hv⟩ := locations_ok j
    let idx := (splitPoint j).1
    let a := (splitPoint j).2
    let i := post[idx]
    have hsplit : post = post.take idx ++ i :: post.drop (idx+1) := by
      rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have hsrc : a ∈ instSrcs i := by simpa [i, List.getElem?_eq_getElem hj] using ha
    change (match runOps cut.1 cut.2 (post.take idx) with
      | none => false
      | some (m,_) => memGet m a == some [([j.val],1)]) = true at hv
    cases hr : runOps cut.1 cut.2 (post.take idx) with
    | none => simp [hr] at hv
    | some mc =>
      obtain ⟨m,c⟩ := mc
      rw [hr] at hv
      refine ⟨post.take idx,i,post.drop (idx+1),m,c,a,[([j.val],1)],
        hsplit,hr,hsrc,eq_of_beq hv,symbol_quad j,?_,symbol_linear j⟩
      exact coeffMod2_eq_false_of_len_ne _ _ (by simp)
  · intro a ha v hv
    have hz : fixture.outputs.all (fun a =>
        !(coeffMod2 [16,16] ((memGet finalState.1 a).getD []))) = true := by decide
    have h := List.all_eq_true.mp hz a ha
    change coeffMod2 [16,16] v = false
    simpa [hv] using h

example : scoreMatmul 4 fixture = some 688 := by decide
#print axioms square_fixture_reads
