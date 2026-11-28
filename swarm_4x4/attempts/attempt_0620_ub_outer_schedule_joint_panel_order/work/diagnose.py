"""Attribute colored read cost to preparations and reductions."""
import argparse
from collections import Counter
from pathlib import Path

import rank_one as probe

parser = argparse.ArgumentParser()
parser.add_argument("ir", nargs="+", type=Path)
args = parser.parse_args()

for path in args.ir:
    trace, addr = probe.ea.parse_ir_to_ssa(path.read_text())
    degree = dict.fromkeys(range(32), 1)
    reads = Counter()
    for op in trace.ops:
        source_degrees = [degree[src] for src in op.srcs]
        degree[op.dest] = sum(source_degrees) if op.code == "mul" else max(source_degrees)
        kind = op.code
        if kind in ("add", "sub"):
            kind = "preparation" if degree[op.dest] == 1 else "reduction"
        reads[kind] += sum(probe.ea.addr_cost(addr[src]) for src in op.srcs)
    reads["exit"] = sum(probe.ea.addr_cost(addr[out]) for out in trace.outputs)
    assert sum(reads.values()) == probe.ea.verify_and_score_ir(path.read_text())
    print(path, dict(reads))
