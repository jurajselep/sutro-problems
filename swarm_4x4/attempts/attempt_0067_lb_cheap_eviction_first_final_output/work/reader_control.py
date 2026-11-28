"""Construct one-import programs with and without a long-lived spill."""
from pathlib import Path
from matmul import score_4x4

INPUTS = list(range(5, 37))
OUTPUTS = list(range(41, 53)) + [1, 2, 3, 4]

def control(early_spill: bool):
    ops = []
    def output(index, dst, acc, scratch):
        i, j = divmod(index, 4)
        for k in range(4):
            ops.append(("mul", acc if k == 0 else scratch, INPUTS[4 * i + k], INPUTS[16 + 4 * k + j]))
            if k:
                ops.append(("add", dst if k == 3 else acc, acc, scratch))
    if early_spill:
        output(12, 53, 1, 2)
    for index, address in enumerate(OUTPUTS[:12]):
        output(index, address, 1, 2)
    if not early_spill:
        output(12, 53, 1, 2)
    for index, address in enumerate(OUTPUTS[13:], 13):
        output(index, address, address, 1)
    ops.append(("copy", 1, 53))
    ir = ",".join(map(str, INPUTS)) + "\n"
    ir += "".join(f"{op} {','.join(map(str, args))}\n" for op, *args in ops)
    ir += ",".join(map(str, OUTPUTS)) + "\n"
    degrees = dict.fromkeys(INPUTS, 1)
    imports = []
    last_write = {}
    for index, (op, dst, *srcs) in enumerate(ops, 1):
        imports.extend((index, address, last_write[address]) for address in srcs
                       if address > 4 and degrees[address] == 2)
        degrees[dst] = 2 if op == "mul" else max(degrees[address] for address in srcs)
        last_write[dst] = index
    first, *rest = sorted(last_write[address] for address in OUTPUTS)
    seventh = rest[5]
    last_expensive = max(last_write[address] for address in OUTPUTS if address > 4)
    assert len(imports) == 1 and last_expensive < imports[0][0]
    assert (imports[0][2] < seventh) == early_spill
    name = "early" if early_spill else "late"
    Path(f"work/{name}_spill.ir").write_text(ir)
    print(f"{name} spill", score_4x4(ir), first, seventh, last_expensive, imports[0])

if __name__ == "__main__":
    control(True)
    control(False)
