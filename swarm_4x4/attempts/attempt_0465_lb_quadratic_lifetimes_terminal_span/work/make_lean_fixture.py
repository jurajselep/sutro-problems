from pathlib import Path

inputs, *ops, exits = Path("work/torsion.ir").read_text().splitlines()
assert len(ops) == 150 and ops[-1] == "add 4,4,62"
encoded = ",\n".join("    ." + op + " " + args.replace(",", " ")
                     for op, args in (line.split() for line in ops))
Path("work/TorsionFixture.lean").write_text(f"""import Matmul4x4.Proofs.PrimeQuadraticCut

open Matmul4x4.Spec Matmul4x4.Proofs.PrimeQuadraticCut
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private def fixture : Program :=
  ⟨[{inputs}],
  [
{encoded}],
  [{exits}]⟩
""" + """
private def cutMem : Mem :=
  ((runOps (List.zip fixture.inputs (symbolicInputs 4)) 0
    (fixture.ops.take 149)).getD ([], 0)).1

private def weight (m : Monom) : Int :=
  if m = [12, 16] ∨ m = [15, 28] then 1 else 0

private def suffix : List Inst := [.add 4 4 62]
private def finalMem : Mem := ((runOps cutMem 0 suffix).getD ([], 0)).1

example : scoreMatmul 4 fixture = some 739 := by decide

private theorem cheap_start (a : Nat) (v : Poly) (ha : a ≤ 25)
    (hv : memGet cutMem a = some v) : residue 4 weight v = 0 := by
  have checked : (List.range 26).map (fun d =>
      residue 4 weight ((memGet cutMem d).getD [])) = List.replicate 26 0 := by decide
  have hi : a < (List.range 26).length := by simp; omega
  have eval := congrArg (fun xs : List Int => xs[a]?) checked
  rw [List.getElem?_map, List.getElem?_eq_getElem hi] at eval
  simp only [List.getElem_range, Option.map_some] at eval
  rw [hv] at eval
  rw [List.getElem?_replicate, ite_eq_left (show a < 26 by omega)] at eval
  exact Option.some.inj eval

example : residue 4 weight ((memGet cutMem 62).getD []) = 2 := by decide
example : residue 4 weight ((memGet finalMem 4).getD []) = 2 := by decide

theorem torsion_fixture_read :
    0 < traceCount (fun u => residue 4 weight u ≠ 0) 25 cutMem suffix := by
  apply residue_read_positive 4 weight 25 suffix
    (f := finalMem) (c := 0) (cf := 10) (a := 4) (v := (memGet finalMem 4).getD [])
  · rfl
  · exact cheap_start
  · change
      (∀ a v, a ∈ instSrcs (.add 4 4 62) → 25 < a →
        memGet cutMem a = some v → True) ∧ _
    have step : stepInst cutMem 0 (.add 4 4 62) = some (finalMem, 10) := by rfl
    rw [step]
    exact ⟨fun _ _ _ _ _ => trivial, trivial, trivial⟩
  · decide
  · decide
  · decide

#print axioms torsion_fixture_read
""")

inputs, *ops, exits = Path("work/two_generators.ir").read_text().splitlines()
assert len(ops) == 154 and ops[-2:] == ["add 1,1,63", "add 4,4,62"]
encoded = ",\n".join("    ." + op + " " + args.replace(",", " ")
                     for op, args in (line.split() for line in ops))
Path("work/TwoTorsionFixture.lean").write_text(f"""import Matmul4x4.Proofs.TorsionChannels

open Matmul4x4.Spec Matmul4x4.Proofs.PrimeQuadraticCut
open Matmul4x4.Proofs.TorsionChannels Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.CutwidthM1 Matmul4x4.Proofs.TierDecomp

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private def fixture : Program :=
  ⟨[{inputs}],
  [
{encoded}],
  [{exits}]⟩
""" + """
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
""")
