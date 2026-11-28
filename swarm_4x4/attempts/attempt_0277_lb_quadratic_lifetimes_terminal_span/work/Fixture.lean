import Matmul4x4.Proofs.PrimeQuadraticCut

open Matmul4x4.Spec Matmul4x4.Proofs.PrimeQuadraticCut

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private def fixture : Program :=
  ⟨[10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41],
  [
    .mul 1 22 29,
    .mul 2 23 33,
    .add 1 1 2,
    .mul 2 24 37,
    .add 1 1 2,
    .mul 2 25 41,
    .add 49 1 2,
    .mul 1 10 26,
    .mul 2 11 30,
    .add 1 1 2,
    .mul 2 12 34,
    .add 1 1 2,
    .mul 2 13 38,
    .add 50 1 2,
    .mul 1 10 27,
    .mul 2 11 31,
    .add 1 1 2,
    .mul 2 12 35,
    .add 1 1 2,
    .mul 2 13 39,
    .add 51 1 2,
    .mul 1 10 28,
    .mul 2 11 32,
    .add 1 1 2,
    .mul 2 12 36,
    .add 1 1 2,
    .mul 2 13 40,
    .add 52 1 2,
    .mul 1 10 29,
    .mul 2 11 33,
    .add 1 1 2,
    .mul 2 12 37,
    .add 1 1 2,
    .mul 2 13 41,
    .add 53 1 2,
    .mul 1 14 26,
    .mul 2 15 30,
    .add 1 1 2,
    .mul 2 16 34,
    .add 1 1 2,
    .mul 2 17 38,
    .add 54 1 2,
    .mul 1 14 27,
    .mul 2 15 31,
    .add 1 1 2,
    .mul 2 16 35,
    .add 1 1 2,
    .mul 2 17 39,
    .add 55 1 2,
    .mul 1 14 28,
    .mul 2 15 32,
    .add 1 1 2,
    .mul 2 16 36,
    .add 1 1 2,
    .mul 2 17 40,
    .add 56 1 2,
    .mul 1 14 29,
    .mul 2 15 33,
    .add 1 1 2,
    .mul 2 16 37,
    .add 1 1 2,
    .mul 2 17 41,
    .add 57 1 2,
    .mul 1 18 26,
    .mul 2 19 30,
    .add 1 1 2,
    .mul 2 20 34,
    .add 1 1 2,
    .mul 2 21 38,
    .add 58 1 2,
    .mul 1 18 27,
    .mul 2 19 31,
    .add 1 1 2,
    .mul 2 20 35,
    .add 1 1 2,
    .mul 2 21 39,
    .add 59 1 2,
    .mul 1 18 28,
    .mul 2 19 32,
    .add 1 1 2,
    .mul 2 20 36,
    .add 1 1 2,
    .mul 2 21 40,
    .add 60 1 2,
    .mul 1 18 29,
    .mul 2 19 33,
    .add 1 1 2,
    .mul 2 20 37,
    .add 1 1 2,
    .mul 2 21 41,
    .add 61 1 2,
    .mul 1 22 26,
    .mul 2 23 30,
    .add 1 1 2,
    .mul 2 24 34,
    .add 1 1 2,
    .mul 2 25 38,
    .add 4 1 2,
    .mul 1 22 27,
    .mul 2 23 31,
    .add 1 1 2,
    .mul 2 24 35,
    .add 1 1 2,
    .mul 2 25 39,
    .add 3 1 2,
    .mul 1 22 28,
    .mul 2 23 32,
    .add 1 1 2,
    .mul 2 24 36,
    .add 1 1 2,
    .mul 2 25 40,
    .add 2 1 2,
    .copy 1 49,
    .add 62 1 1,
    .add 1 1 62,
    .sub 1 1 62],
  [50,51,52,53,54,55,56,57,58,59,60,61,4,3,2,1]⟩

private def cutMem : Mem :=
  ((runOps (List.zip fixture.inputs (symbolicInputs 4)) 0
    (fixture.ops.take 115)).getD ([], 0)).1

private def weight (m : Monom) : Int := if m = [12, 19] then 1 else 0

example : scoreMatmul 4 fixture = some 970 := by decide

-- The coefficient of the target monomial vanishes in all four cheap cells
-- mod 3, but the carrier at address 1 survives mod 2.
example : (List.range 4).map (fun i =>
    residue 3 weight ((memGet cutMem (i + 1)).getD [])) = [0, 0, 0, 0] := by decide

example : residue 2 weight ((memGet cutMem 1).getD []) = 1 := by decide

example : residue 3 weight ((memGet cutMem 62).getD []) = 2 := by decide

private def tailOp : List Inst := [.sub 1 1 62]
private def finalMem : Mem := ((runOps cutMem 0 tailOp).getD ([], 0)).1
private def finalValue : Poly := (memGet finalMem 1).getD []

private theorem cheap_start (a : Nat) (v : Poly) (ha : a ≤ 4)
    (hv : memGet cutMem a = some v) : residue 3 weight v = 0 := by
  have checked : (List.range 5).map (fun d =>
      residue 3 weight ((memGet cutMem d).getD [])) = [0, 0, 0, 0, 0] := by decide
  have hi : a < (List.range 5).length := by simp; omega
  have eval := congrArg (fun xs : List Int => xs[a]?) checked
  rw [List.getElem?_map, List.getElem?_eq_getElem hi] at eval
  simp only [List.getElem_range, Option.map_some] at eval
  rw [hv] at eval
  have haz : ([0, 0, 0, 0, 0] : List Int)[a]? = some 0 := by
    obtain rfl | rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
    all_goals decide
  rw [haz] at eval
  exact Option.some.inj eval

theorem ternary_fixture_read :
    0 < Matmul4x4.Proofs.SpaceTime.traceCount
      (fun u => residue 3 weight u ≠ 0) 4 cutMem tailOp := by
  apply residue_read_positive 3 weight 4 tailOp
    (f := finalMem) (c := 0) (cf := 9) (a := 1) (v := finalValue)
  · rfl
  · exact cheap_start
  · change
      (∀ a v, a ∈ Matmul4x4.Proofs.TierDecomp.instSrcs (.sub 1 1 62) →
        4 < a → memGet cutMem a = some v → True) ∧ _
    have step : stepInst cutMem 0 (.sub 1 1 62) = some (finalMem, 9) := by rfl
    rw [step]
    exact ⟨fun _ _ _ _ _ => trivial, trivial, trivial⟩
  · decide
  · decide
  · decide

#print axioms ternary_fixture_read
