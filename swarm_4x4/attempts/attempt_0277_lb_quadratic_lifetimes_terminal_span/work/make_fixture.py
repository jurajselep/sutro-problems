from pathlib import Path


def nat_list(line):
    return "[" + line.strip() + "]"


lines = Path("work/triple.ir").read_text().splitlines()
ops = []
for line in lines[1:-1]:
    code, args = line.split()
    ops.append("    ." + code + " " + args.replace(",", " "))
encoded = ",\n".join(ops)
Path("work/Fixture.lean").write_text(f"""import Matmul4x4.Proofs.PrimeQuadraticCut

open Matmul4x4.Spec Matmul4x4.Proofs.PrimeQuadraticCut

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private def fixture : Program :=
  ⟨{nat_list(lines[0])},
  [
{encoded}],
  {nat_list(lines[-1])}⟩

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
""")

with Path("work/Fixture.lean").open("a") as file:
    file.write("""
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
""")
