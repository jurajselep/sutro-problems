"""Emit kernel checks for the independent mixed-pivot controls."""
from pathlib import Path

from pivot_probe import addresses, score_4x4

source = ["""import Matmul4x4.Locked.Spec
open Matmul4x4.Spec
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
"""]
for name in ("mixed_pivot", "mixed_inplace"):
    ir = Path(f"work/{name}.ir").read_text()
    inputs, *ops, outputs = ir.splitlines()
    literal = ",\n    ".join("." + op.split()[0] + " " + " ".join(map(str, addresses(op))) for op in ops)
    source.append(f"""
def {name} : Program := {{
  inputs := {addresses(inputs)}
  ops := [
    {literal}
  ]
  outputs := {addresses(outputs)}
}}

theorem {name}_score : scoreMatmul 4 {name} = some {score_4x4(ir)} := rfl
theorem {name}_valid : ValidMatmul4x4 {name} := by
  unfold ValidMatmul4x4
  rw [{name}_score]
  rfl

#print axioms {name}_valid
""")

Path("work/Controls.lean").write_text("\n".join(source))
