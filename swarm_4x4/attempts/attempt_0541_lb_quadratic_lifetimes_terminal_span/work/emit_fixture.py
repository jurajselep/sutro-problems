from pathlib import Path

lines = Path("work/staggered_2loss.ir").read_text().splitlines()
instructions = []
for line in lines[1:-1]:
    op, operands = line.split()
    instructions.append(f"    .{op} {operands.replace(',', ' ')}")
text = """import Matmul4x4.Proofs.StaggeredCut
open Matmul4x4.Spec
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def staggered : Program where
  inputs := [%s]
  ops := [
%s
  ]
  outputs := [%s]

theorem staggered_score : scoreMatmul 4 staggered = some 1048 := rfl
theorem staggered_valid : ValidMatmul4x4 staggered := by
  unfold ValidMatmul4x4
  rw [staggered_score]
  rfl
""" % (lines[0], ",\n".join(instructions), lines[-1])
Path("work/FixtureData.lean").write_text(text)
