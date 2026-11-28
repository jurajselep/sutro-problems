"""Generate pure-kernel validity and score checks for the modified IRs."""
from pathlib import Path

from probe import addresses, score

declarations = ["""import Matmul4x4.Locked.Spec
open Matmul4x4.Spec
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
"""]
for name in ("square_control", "square_inplace", "dense_square"):
    ir = Path(f"work/{name}.ir").read_text()
    inputs, *ops, outputs = ir.splitlines()
    literal = ",\n    ".join("." + op.split()[0] + " " + " ".join(map(str, addresses(op))) for op in ops)
    declarations.append(f"""
def {name} : Program := {{
  inputs := {addresses(inputs)}
  ops := [
    {literal}
  ]
  outputs := {addresses(outputs)}
}}

theorem {name}_score : scoreMatmul 4 {name} = some {score(ir)} := rfl
theorem {name}_valid : ValidMatmul4x4 {name} := by
  unfold ValidMatmul4x4
  rw [{name}_score]
  rfl

#print axioms {name}_valid
""")
Path("work/Controls.lean").write_text("\n".join(declarations))
