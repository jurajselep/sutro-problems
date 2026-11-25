"""Emit `Matmul4x4/UpperBound.lean` from an `.ir` file."""
from __future__ import annotations

import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, ROOT)

import matmul  # noqa: E402
from matmul import matmul as mm  # noqa: E402


def emit_upper_bound_lean(ir_text: str, out_lean_path: str) -> int:
    cost = matmul.score_4x4(ir_text)
    inputs, ops, outputs = mm._parse(ir_text)
    inst_strs = []
    for opc, oprs in ops:
        if opc == "copy":
            dst, src = oprs
            inst_strs.append(f"    .copy {dst} {src}")
        else:
            if len(oprs) == 3:
                dst, s1, s2 = oprs
            else:
                dst, s2 = oprs
                s1 = dst
            inst_strs.append(f"    .{opc} {dst} {s1} {s2}")

    ops_block = ",\n".join(inst_strs)
    in_str = ", ".join(map(str, inputs))
    out_str = ", ".join(map(str, outputs))

    lean_src = f"""import Matmul4x4.Locked.Spec

namespace Matmul4x4.UpperBound

open Matmul4x4.Spec

def bestUBScore : Nat := {cost}

def bestProgram : Program := {{
  inputs := [{in_str}],
  ops := [
{ops_block}
  ],
  outputs := [{out_str}]
}}

set_option maxRecDepth 200000 in
theorem bestProgram_score : scoreMatmul 4 bestProgram = some bestUBScore := rfl

set_option maxRecDepth 200000 in
theorem bestProgram_cost : bestProgram.cost = bestUBScore := rfl

theorem bestProgram_valid : ValidMatmul4x4 bestProgram := by
  unfold ValidMatmul4x4
  rw [bestProgram_score, bestProgram_cost]

theorem matmul_4x4_upper_bound : ∃ p : Program, ValidMatmul4x4 p ∧ p.cost ≤ bestUBScore := by
  refine ⟨bestProgram, bestProgram_valid, ?_⟩
  rw [bestProgram_cost]
  exact Nat.le_refl _

end Matmul4x4.UpperBound
"""
    os.makedirs(os.path.dirname(out_lean_path), exist_ok=True)
    with open(out_lean_path, "w", encoding="utf-8") as f:
        f.write(lean_src)
    return cost


if __name__ == "__main__":
    ir_path = sys.argv[1]
    out_path = sys.argv[2]
    c = emit_upper_bound_lean(open(ir_path, encoding="utf-8").read(), out_path)
    print(f"Emitted {out_path} with cost={c}")
