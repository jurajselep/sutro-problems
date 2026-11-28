"""Price extra copy slots using valid identity-copy markers on adjoint traces."""
from collections import defaultdict
import importlib.util
from pathlib import Path
import random
import sys

from adjoint import WORK, parse_ir_to_ssa
from exact_alloc import verify_and_score_ir
from matmul import matmul as mm

SOURCE = next(WORK.parent.parent.glob("attempt_0020*/work/search.py"))
spec = importlib.util.spec_from_file_location("route_pricing", SOURCE)
pricing = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pricing)

def mark_slots(text, seed, count):
    program, physical = parse_ir_to_ssa(text)
    ins, raw, outs = mm._parse(text)
    owner = {v: v for v in range(32)}
    readers = defaultdict(list)
    for pos, op in enumerate(program.ops):
        for src in op.srcs:
            if src in owner:
                readers[src].append(pos)
        if op.code == "copy":
            owner[op.dest] = owner[op.srcs[0]]
    rng = random.Random(seed)
    marks = defaultdict(list)
    chosen = set()
    # Select gaps immediately before or after an existing neighboring capture.
    copies = [n for n, op in enumerate(program.ops) if op.code == "copy"]
    candidates = []
    for pos in copies:
        for gap in range(max(0, pos-3), min(len(raw), pos+4)):
            for node, root in owner.items():
                birth = max(0,node-31)
                if birth <= gap and readers[node] and gap <= max(readers[node]):
                    if all(abs(gap-n) >= 2 for n in readers[node]):
                        candidates.append((gap, node, root))
    rng.shuffle(candidates)
    for gap, node, root in candidates:
        if root in chosen or gap in marks:
            continue
        marks[gap].append(physical[node])
        chosen.add(root)
        if len(chosen) == count:
            break
    lines = [",".join(map(str, ins))]
    for pos, (code, args) in enumerate(raw):
        for address in marks[pos]:
            lines.append(f"copy {address},{address}")
        lines.append(f"{code} " + ",".join(map(str,args)))
    lines.append(",".join(map(str, outs)))
    return "\n".join(lines) + "\n", {g: addrs for g, addrs in marks.items() if addrs}

if __name__ == "__main__":
    path, seed, seconds, target = Path(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    marked, marks = mark_slots(path.read_text(), seed, 10)
    print("copy slot markers", marks, "marked score", verify_and_score_ir(marked), flush=True)
    (WORK / f"marked_{seed}.ir").write_text(marked)
    pricing.solve(marked, WORK / f"dense_{seed}.ir", True, seconds, sys.stdout, target)
