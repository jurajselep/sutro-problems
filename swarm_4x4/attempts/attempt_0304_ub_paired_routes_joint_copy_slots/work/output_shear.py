"""Probe output-axis shears with cancellation by an existing donor subtree."""
import argparse
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0244*/work"))))
from shear import certified_floor, ea


def cases(tags, subset_mode):
    available = {(c, mask) for kind, c, mask in tags.values() if kind == "C"}
    for target, donor in permutations(range(4), 2):
        for mask in range(1, 16):
            columns = [j for j in range(4) if (4*donor+j, mask) in available]
            for size in (range(1, len(columns)+1) if subset_mode else [len(columns)]):
                if size:
                    for affected in combinations(columns, size):
                        yield target, donor, mask, affected


def transform(program, tags, case, placement, source_policy, anchor):
    target, donor, mask, columns = case
    q_values = {(c, m): v for v, (kind, c, m) in tags.items() if kind == "C"}
    after = {}
    outputs = list(program.outputs)
    fresh = iter(range(32+len(program.ops), 1000))

    for col in columns:
        target_output = 4*target+col
        target_value = None
        if placement == "subtree":
            target_value = q_values.get((target_output, mask))
        elif placement == "prefix":
            containers = [(m.bit_count(), v) for (c, m), v in q_values.items()
                          if c == target_output and m & mask == mask]
            target_value = min(containers)[1]
        if target_value is None:
            target_value = program.outputs[target_output]
        donor_value = q_values[4*donor+col, mask]
        new_value = next(fresh)
        after.setdefault(max(target_value, donor_value), []).append(
            ea.SSAOp("sub", new_value, (target_value, donor_value)))
        if target_value in outputs:
            outputs[target_output] = new_value

    latest = {tag: v for v, tag in tags.items() if v < 32}
    copy_parents = {op.dest: op.srcs[0] for op in program.ops if op.code == "copy"}
    input_versions = {}
    if anchor == "donor":
        for v, tag in tags.items():
            if tag[0] != "C":
                input_versions.setdefault(tag, []).append(v)
    last_read = {}
    ready = {}
    forms = {}
    result = []
    delays = {}
    for op in program.ops:
        if op.code == "copy":
            latest[tags[op.dest]] = op.dest
        kind, c, support = tags[op.dest]
        sources = op.srcs
        if op.code == "mul" and kind == "C" and c//4 == target and c%4 in columns and mask & support:
            k = support.bit_length()-1
            if k not in forms:
                roots = (4*target+k, 4*donor+k)
                inputs = tuple(latest[tags[r]] for r in roots) if source_policy == "latest" else roots
                forms[k] = next(fresh)
                form = ea.SSAOp("add", forms[k], inputs)
                if anchor in ("capture", "replace") and inputs[0] in copy_parents:
                    capture = inputs[0]
                    donor_copies = ready.get(tags[roots[1]], ())
                    donor_source = next((v for v in reversed(donor_copies) if v <= capture), roots[1])
                    target_source = copy_parents[capture] if anchor == "replace" else capture
                    form = ea.SSAOp("add", forms[k], (target_source, donor_source))
                    delays.setdefault(capture, []).append(form)
                elif anchor == "donor" and tags[roots[1]] in last_read:
                    donor_step, donor_source = last_read[tags[roots[1]]]
                    target_source = max(v for v in input_versions[tags[roots[0]]] if v <= donor_step)
                    form = ea.SSAOp("add", forms[k], (target_source, donor_source))
                    delays.setdefault(donor_step, []).append(form)
                else:
                    result.append(form)
            sources = tuple(forms[k] if tags[s][0] == "A" else s for s in sources)
        result.append(ea.SSAOp(op.code, op.dest, sources))
        if op.code == "copy":
            ready.setdefault(tags[op.dest], []).append(op.dest)
        if anchor == "donor":
            for v in op.srcs:
                if tags[v][0] != "C":
                    last_read[tags[v]] = (op.dest, v)
        result.extend(after.get(op.dest, ()))

    # Replay newly introduced quadratic dependencies. A target parent that was
    # scheduled too early waits until its corrected child is available.
    replacements = {correction.srcs[0]: correction.dest
                    for corrections in after.values() for correction in corrections}
    correction_ids = set(replacements.values())
    return schedule(result, outputs, replacements, correction_ids, delays)


def schedule(operations, outputs, replacements=None, correction_ids=(), delays=None):
    replacements = replacements or {}
    delays = delays or {}
    pending = []
    ordered = []
    defined = set(range(32))

    def issue(op):
        ordered.append(op)
        defined.add(op.dest)
        for form in delays.get(op.dest, ()):
            assert all(s in defined for s in form.srcs)
            ordered.append(form)
            defined.add(form.dest)

    for op in operations:
        if op.dest not in correction_ids:
            op = ea.SSAOp(op.code, op.dest, tuple(replacements.get(s, s) for s in op.srcs))
        pending.append(op)
        while True:
            ready_index = next((idx for idx, item in enumerate(pending)
                                if all(s in defined for s in item.srcs)), None)
            if ready_index is None:
                break
            issue(pending.pop(ready_index))
    assert not pending
    return ea.canonicalize_ssa(ea.SSAProgram(ordered, tuple(outputs)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expanded", action="store_true")
    parser.add_argument("--replace", action="store_true", help="test forms bypassing an input capture")
    parser.add_argument("--prefix", action="store_true", help="correct earliest containing target subtree")
    parser.add_argument("--donor", action="store_true", help="form at preceding donor input read")
    args = parser.parse_args()
    subset_mode = args.expanded or args.replace or args.prefix or args.donor
    control_text = (WORK/"control.ir").read_text()
    control, _ = ea.parse_ir_to_ssa(control_text)
    assert ea.verify_and_score_ir(control_text) == 665
    best = float("inf")
    minimum = float("inf")
    metrics = Counter()
    seen = set()
    mode = next((name for name in ("donor", "prefix", "replace", "expanded")
                 if getattr(args, name)), "probe")
    out = WORK/mode
    with out.with_suffix(".tsv").open("w") as log:
        for axis, base in [("rows", control), ("cols", ea.transpose_ssa(control))]:
            tags = ea.decompile_semantics(base)
            for case in cases(tags, subset_mode):
                policies = [("final", "latest", "first")]
                if args.expanded:
                    policies += [("subtree", "latest", "first"), ("final", "root", "first"),
                                 ("subtree", "root", "first"), ("subtree", "latest", "capture"),
                                 ("final", "latest", "capture")]
                if args.replace:
                    policies = [("subtree", "latest", "replace"), ("final", "latest", "replace")]
                if args.prefix:
                    policies = [("prefix", "latest", anchor) for anchor in ("first", "replace")]
                if args.donor:
                    policies = [(placement, "latest", "donor") for placement in ("prefix", "final")]
                for placement, source, anchor in policies:
                    trace = transform(base, tags, case, placement, source, anchor)
                    if axis == "cols":
                        trace = ea.transpose_ssa(trace)
                    signature = (tuple(trace.ops), trace.outputs)
                    if signature in seen:
                        metrics["duplicate"] += 1
                        continue
                    seen.add(signature)
                    num, den = certified_floor(trace)
                    lower = (num+den-1)//den
                    label = (axis, case, placement, source, anchor)
                    print(*label, lower, num, den, sep="\t", file=log, flush=True)
                    metrics["distinct"] += 1
                    metrics["excluded_664"] += lower > 664
                    minimum = min(minimum, lower)
                    if lower >= best:
                        continue
                    layout, score, optimal = ea.solve_tier_exact(trace, max_tier=8, time_limit=3)
                    metrics["allocated"] += 1
                    if layout and score < best:
                        ir = ea.emit_ir_from_ssa(trace, layout)
                        assert ea.verify_and_score_ir(ir) == score
                        best = score
                        out.with_suffix(".ir").write_text(ir)
                        print("best", score, "floor", lower, "optimal", optimal, label,
                              dict(Counter(op.code for op in trace.ops)), flush=True)
    print("summary", dict(metrics), "minimum floor", minimum, "best", best, flush=True)


if __name__ == "__main__":
    main()
