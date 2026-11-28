"""Recover and exactly color the best-bounded trace for each completed anchor."""
from ast import literal_eval
from pathlib import Path
import sys

from rectangle import WORK, ea, variants


def main():
    anchor = None
    key = None
    floor = 0
    for line in Path(sys.argv[1]).read_text().splitlines():
        if line.startswith("control "):
            _, filename, _ = line.split()
            anchor, key = Path(filename), None
        elif line.startswith("bound "):
            _, lower, description = line.split(maxsplit=2)
            if key is None or int(lower) < floor:
                floor, key = int(lower), literal_eval(description)
        elif line.startswith("summary "):
            program, _ = ea.parse_ir_to_ssa(anchor.read_text())
            changed = next(changed for candidate, changed in variants(program, range(4), True)
                           if candidate == key)
            addresses, cost, exact = ea.solve_tier_exact(changed, time_limit=10)
            assert addresses and exact
            ir = ea.emit_ir_from_ssa(changed, addresses)
            assert ea.verify_and_score_ir(ir) == cost
            print(anchor, floor, cost, key, flush=True)
            (WORK / f"broad-{anchor.stem}.ir").write_text(ir)


if __name__ == "__main__":
    main()
