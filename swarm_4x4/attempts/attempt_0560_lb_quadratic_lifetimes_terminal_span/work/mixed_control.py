"""Emit a standard matmul using an integer-unimodular inner change of basis."""
from pathlib import Path


def build():
    code = [",".join(map(str, range(1, 33)))]
    fresh = 33

    def emit(op, *src):
        nonlocal fresh
        dst = fresh
        fresh += 1
        code.append(f"{op} " + ",".join(map(str, (dst, *src))))
        return dst

    def reduce(values, op="add"):
        a, *tail = values
        for b in tail:
            a = emit(op, a, b)
        return a

    # The first seven A coordinates remain unread at cut 25.
    homes = list(range(1, 8)) + [emit("copy", a) for a in range(8, 33)]
    left = []
    for i in range(4):
        row = homes[4*i:4*i+4]
        total = reduce(row)
        left.append([emit("add" if k < 2 else "sub", entry, total)
                     for k, entry in enumerate(row)])
    right = []
    for j in range(4):
        b0, b1, b2, b3 = (homes[16+4*k+j] for k in range(4))
        delta = emit("sub", emit("add", b0, b1), emit("add", b2, b3))
        right.append([emit("sub", entry, delta) for entry in (b0, b1, b2, b3)])
    outputs = [reduce([emit("mul", left[i][k], right[j][k]) for k in range(4)])
               for i in range(4) for j in range(4)]
    code.append(",".join(map(str, outputs)))
    return "\n".join(code) + "\n"


def emit_lean(ir, path):
    inputs, *instructions, outputs = ir.splitlines()
    ops = []
    for instruction in instructions:
        op, args = instruction.split()
        ops.append(f".{op} " + args.replace(",", " "))
    ops = ",\n  ".join(ops)
    path.write_text(f"""import Matmul4x4.Proofs.UnopenedFlattening

open Matmul4x4.Spec Matmul4x4.Proofs.UnopenedFlattening
namespace MixedControl

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def program : Program := ⟨[{inputs}], [
  {ops}
], [{outputs}]⟩

theorem valid : ValidMatmul4x4 program := by
  unfold ValidMatmul4x4
  decide
theorem cost : program.cost = 3722 := by decide

private def unopened : Matmul4x4.Proofs.Algebra.LinVec := fun u => u.val < 7
theorem partner_count : (partnerRows unopened).length = 16 := by decide

#print axioms valid
#print axioms partner_count

end MixedControl
""")


if __name__ == "__main__":
    ir = build()
    destination = Path(__file__).resolve().parent
    (destination / "mixed_control.ir").write_text(ir)
    emit_lean(ir, destination / "MixedControl.lean")
