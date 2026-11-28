"""Check domination by replacing each mixed form with a physical copy."""
import argparse
from math import isqrt
from pathlib import Path

from alternating import ea, certified_floor


def shadow(path):
    text = path.read_text()
    lines = text.splitlines()
    program, _ = ea.parse_ir_to_ssa(text)
    assert len(lines) == len(program.ops) + 2
    root = {value: value for value in range(32)}
    removed = []
    for index, op in enumerate(program.ops, 1):
        if op.code == "copy":
            root[op.dest] = root[op.srcs[0]]
        elif op.code in ("add", "sub") and all(source in root for source in op.srcs):
            left, right = (root[source] for source in op.srcs)
            assert left // 16 != right // 16
            dest, source, discarded = lines[index].split()[1].split(",")
            lines[index] = f"copy {dest},{source}"
            removed.append(1 + isqrt(int(discarded) - 1))
    assert len(removed) == 2
    witness = "\n".join(lines) + "\n"
    old_score = ea.verify_and_score_ir(text)
    score = ea.verify_and_score_ir(witness)
    assert old_score - score == sum(removed)
    path.with_name(path.stem + "_shadow.ir").write_text(witness)
    trace, _ = ea.parse_ir_to_ssa(witness)
    num, den = certified_floor(trace)
    layout, recost, optimal = ea.solve_tier_exact(trace, max_tier=8, time_limit=4)
    assert layout and optimal and recost == (num + den - 1) // den
    print(path.name, "mixed", old_score, "copy shadow", score,
          "discarded tiers", removed, "recolored shadow", recost, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("witnesses", nargs="+", type=Path)
    for path in parser.parse_args().witnesses:
        shadow(path)
