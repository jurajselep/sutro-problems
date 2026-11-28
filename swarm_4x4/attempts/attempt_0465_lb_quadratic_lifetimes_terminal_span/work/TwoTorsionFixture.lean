import Matmul4x4.Proofs.TorsionChannels

open Matmul4x4.Spec Matmul4x4.Proofs.PrimeQuadraticCut
open Matmul4x4.Proofs.TorsionChannels Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.TierDecomp

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private def fixture : Program :=
  ⟨[3,8,9,14,4,17,21,28,2,12,23,39,7,13,22,29,1,5,10,6,26,19,18,11,20,24,37,27,32,31,30,38],
  [
    .mul 40 1 3,
    .mul 25 1 2,
    .mul 15 1 7,
    .mul 16 1 4,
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
    .add 4 22 4,
    .add 19 40 40,
    .copy 63 19,
    .sub 1 1 19,
    .add 19 19 19,
    .add 18 22 22,
    .copy 62 18,
    .sub 4 4 18,
    .add 18 18 18,
    .sub 14 4 4,
    .sub 20 4 4,
    .sub 21 4 4,
    .sub 22 4 4,
    .sub 23 4 4,
    .sub 24 4 4,
    .sub 25 4 4,
    .add 1 1 63,
    .add 4 4 62],
  [1,8,5,11,9,15,13,17,3,10,16,12,4,2,7,6]⟩

private def cutMem : Mem :=
  ((runOps (List.zip fixture.inputs (symbolicInputs 4)) 0
    (fixture.ops.take 152)).getD ([], 0)).1

private def w₁ (m : Monom) : Int :=
  if m = [0, 16] ∨ m = [1, 20] then 1 else 0

private def w₂ (m : Monom) : Int :=
  if m = [12, 16] ∨ m = [15, 28] then 1 else 0

private def head : Inst := .add 1 1 63
private def tail : Inst := .add 4 4 62
private def suffix : List Inst := [head, tail]
private def afterHead : Mem := ((stepInst cutMem 0 head).getD ([], 0)).1
private def finalMem : Mem := ((runOps cutMem 0 suffix).getD ([], 0)).1

example : scoreMatmul 4 fixture = some 779 := by decide

private theorem cheap_start (a : Nat) (v : Poly) (ha : a ≤ 25)
    (hv : memGet cutMem a = some v) :
    pairing w₁ v % 4 = 0 ∧ pairing w₂ v % 4 = 0 := by
  have checked : (List.range 26).map (fun d =>
      let v := (memGet cutMem d).getD []
      (pairing w₁ v % 4, pairing w₂ v % 4)) = List.replicate 26 (0, 0) := by decide
  have hi : a < (List.range 26).length := by simp; omega
  have eval := congrArg (fun xs : List (Int × Int) => xs[a]?) checked
  rw [List.getElem?_map, List.getElem?_eq_getElem hi] at eval
  simp only [List.getElem_range, Option.map_some] at eval
  rw [hv, List.getElem?_replicate, ite_eq_left (show a < 26 by omega)] at eval
  exact Prod.mk.inj (Option.some.inj eval)

theorem two_torsion_fixture_reads : 2 ≤ countGt 25 (allSrcs suffix) := by
  apply Nat.le_trans _ (payload_length_le_reads 25 cutMem 0 suffix)
  apply two_expensive_payloads w₁ w₂ 25 suffix (f := finalMem) (cf := 19)
    (a := 1) (b := 4) (v := (memGet finalMem 1).getD []) (u := (memGet finalMem 4).getD [])
  · rfl
  · exact cheap_start
  · have head_step : stepInst cutMem 0 head = some (afterHead, 9) := by rfl
    have tail_step : stepInst afterHead 9 tail = some (finalMem, 19) := by rfl
    dsimp only [head, tail] at head_step tail_step
    simp [suffix, Covered, head_step, tail_step, head, tail]
  all_goals decide

#print axioms two_expensive_payloads
#print axioms two_torsion_fixture_reads
