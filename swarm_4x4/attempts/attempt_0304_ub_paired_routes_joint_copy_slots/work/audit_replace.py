"""Measure the subset where the shear eliminates an incumbent copy."""
from ast import literal_eval
from collections import Counter
from pathlib import Path

from align_shear import emit
from output_shear import ea, transform

WORK = Path(__file__).resolve().parent


def main():
    control, _ = ea.parse_ir_to_ssa((WORK/"control.ir").read_text())
    bases = {"rows": control, "cols": ea.transpose_ssa(control)}
    tags = {axis: ea.decompile_semantics(base) for axis, base in bases.items()}
    control_copies = sum(op.code == "copy" for op in control.ops)
    eliminations = Counter()
    lowest = {}
    with (WORK/"replace.tsv").open() as log:
        for line in log:
            axis, case, placement, source, anchor, lower, _, _ = line.strip().split("\t")
            lower = int(lower)
            case = literal_eval(case)
            trace = transform(bases[axis], tags[axis], case, placement, source, anchor)
            removed = control_copies - sum(op.code == "copy" for op in trace.ops)
            eliminations[removed] += 1
            if removed > 0 and (removed not in lowest or lower < lowest[removed][0]):
                lowest[removed] = (lower, axis, case, placement, trace)
    print("copy elimination distribution", dict(sorted(eliminations.items())))
    for removed, (lower, axis, case, placement, trace) in sorted(lowest.items()):
        if axis == "cols":
            trace = ea.transpose_ssa(trace)
        score = emit(trace, f"removed_{removed}.ir", lower)
        print("copies removed", removed, "lower", lower, "score", score, axis, case, placement)


if __name__ == "__main__":
    main()
