"""Deterministic replay of the two improvements to the historical 720 witness."""
from pathlib import Path
from probe315 import SSAOp, SSAProgram, canonicalize_ssa, measure, parse_ir_to_ssa

source, _ = parse_ir_to_ssa(Path("work/control720.ir").read_text())
original = source.ops[38]
assert original == SSAOp("add", 70, (61, 54))
ops = list(source.ops)
ops.remove(original)
ops.insert(31, SSAOp("add", 70, (49, 62)))
program = canonicalize_ssa(SSAProgram(ops, source.outputs))
_, cost, exact = measure(program, limit=8)
assert exact and cost == 717, (cost, exact)

capture = ops[2]
assert capture.code == "copy" and capture.srcs == (17,)
ops = [
    SSAOp(op.code, op.dest, tuple(17 if src == capture.dest else src for src in op.srcs))
    for op in ops if op is not capture
]
program = canonicalize_ssa(SSAProgram(ops, source.outputs))
ir, cost, exact = measure(program, limit=8)
assert exact and cost == 716 and ir, (cost, exact)
Path("work/replay716.ir").write_text(ir)
print("Replay scores 720 -> 717 -> 716")
