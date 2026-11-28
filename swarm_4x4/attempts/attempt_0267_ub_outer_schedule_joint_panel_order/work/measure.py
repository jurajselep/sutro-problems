"""Compare the column-0 witness with dispatch at fixed-operation cuts."""
from collections import Counter
from pathlib import Path

from panel import Panel, ea


def profile(path):
    raw = path.read_text()
    program, addresses = ea.parse_ir_to_ssa(raw)
    semantics = ea.decompile_semantics(program)
    fixed_ids = {i: i for i in range(32)}
    signature = []
    operations = Counter()
    branches = []
    for op in program.ops:
        operations[op.code] += sum(ea.addr_cost(addresses[v]) for v in op.srcs)
        if op.code == "add":
            if semantics[op.dest] == ("C", 0, 15):
                branches = sorted(semantics[v][2] for v in op.srcs)
        else:
            signature.append((op.code, tuple(fixed_ids[v] for v in op.srcs)))
            fixed_ids[op.dest] = 32 + len(signature)
    operations["exit"] = sum(ea.addr_cost(addresses[v]) for v in program.outputs)
    panel = Panel(raw, (0, 4, 8, 12))
    area, _, peak = panel.pressure(panel.base, 0, 0)
    return program, signature, operations, branches, area, peak


def main():
    control = profile(Path("work/control.ir"))
    candidate = profile(Path("candidate/best_4x4.ir"))
    assert len(control[1]) == 89 and control[1] == candidate[1]
    assert control[2] == candidate[2] == {"mul": 226, "add": 262, "copy": 126, "exit": 51}
    assert control[3:] == ([1, 14], 580, 6)
    assert candidate[3:] == ([6, 9], 574, 6)
    placement, score, exact = ea.solve_tier_exact(candidate[0], max_tier=8)
    assert placement and exact and score == 665
    print("Verified routing, balanced branch masks, 580 to 574 live-sum area, and optimal 665 placement.")


if __name__ == "__main__":
    main()
