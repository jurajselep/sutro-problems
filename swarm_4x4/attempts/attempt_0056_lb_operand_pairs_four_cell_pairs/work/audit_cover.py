"""Replay the paired-cover charges on the accepted control."""
from collections import Counter
import csv
from pathlib import Path
import sys

base = Path(__file__).resolve().parent
sys.path.insert(0, str(next(base.parents[1].glob("attempt_0043_*/work"))))
from product_transitions import live_products, trace

program = Path(sys.argv[1])
steps, outputs = trace(program)
exact = live_products(steps, outputs)
historical = set(steps[0].cheap)
added = Counter()
reads = Counter()
previous = set()
writer = csv.writer(sys.stdout)
writer.writerow(["instruction", "operand", "address", "direction", "previous_operand",
                 "cheap_now", "cheap_before", "new_cover_entry"])
for i, step in enumerate(steps):
    reads["N1"] += sum(a > 1 and q == 0 for a, (_, q) in
                       zip(step.src, step.operands)) if step.op != "mul" else 0
    reads["M4"] += sum(a > 4 and q == 0 for a, (_, q) in
                       zip(step.src, step.operands)) if step.op == "mul" else 0
    reads["Q1"] += sum(a > 1 and q != 0 for a, (_, q) in zip(step.src, step.operands))
    if step.op in {"add", "sub"} and step.quadratic == 0:
        reads["cancel"] += sum(a > 1 and q != 0 for a, (_, q) in
                               zip(step.src, step.operands))
    if i in exact:
        for side, (a, (direction, q)) in enumerate(zip(step.src, step.operands), 1):
            new = direction not in historical
            assert q == 0 and direction
            assert a > 4 or not new
            writer.writerow([i+1, side, a, hex(direction), direction in previous,
                             direction in step.cheap, direction in historical, new])
            if new:
                historical.add(direction)
                added["outside product"] += 1
        previous = {direction for direction, _ in step.operands}
    if i+1 < len(steps):
        arrivals = steps[i+1].cheap - historical
        if arrivals:
            assert len(arrivals) == 1 and step.op != "mul" and step.dst <= 4
            if step.op == "copy":
                assert step.src[0] > 4
            else:
                assert len(set(step.src)) == 2 and max(step.src) > 1
            historical.update(arrivals)
            added[step.op] += len(arrivals)

assert len(historical) <= 4 + reads["N1"] + reads["M4"] + reads["cancel"]
assert len(exact) + 32 + 2*reads["cancel"] <= 2*reads["Q1"]
print(f"products={len(exact)} cover={len(historical)} additions={dict(added)} reads={dict(reads)}",
      file=sys.stderr)
