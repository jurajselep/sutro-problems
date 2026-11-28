"""Audit window edges and retain only arithmetic orders absent from the graph."""
from collections import Counter
from pathlib import Path
import sys

from check_archive import records
from exact_alloc import parse_ir_to_ssa, decompile_semantics
import matmul


def key(ir):
    program, _ = parse_ir_to_ssa(ir)
    sem = decompile_semantics(program)
    return tuple(sem[op.dest] for op in program.ops if op.code != "copy")


reference, output, *sources = sys.argv[1:]
known = {}
for ref in reference.split(","):
    for cost, vertex, kind, ir in records(ref):
        if kind in "VW":
            known[key(ir)] = vertex
next_id = max(known.values())+1
stats = Counter()
with Path(output).open("wb") as pack, Path(output).with_suffix(".edges").open("w") as edges:
    for path in sources:
        log = Path(path).with_suffix(".log")
        spans = iter([line.split()[1:] for line in log.read_text().splitlines()
                      if line.startswith("tie ")])
        for cost, parent, kind, ir in records(path):
            assert matmul.score_4x4(ir) == cost
            stats[path, "scored"] += 1
            if kind == "X":
                print("exit", path, parent, cost)
                continue
            parent_text, realization, begin, width = next(spans)
            assert parent == int(parent_text)
            order = key(ir)
            if order in known:
                continue
            node = next_id
            next_id += 1
            known[order] = node
            stats[path, "new_order"] += 1
            data = ir.encode()
            pack.write(f"{len(data)} {cost} {node} W\n".encode())
            pack.write(data)
            print(parent, realization, node, begin, width, file=edges)
print(dict(stats))
