"""Probe parity rotations whose decoder sites are first product readers."""
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
import argparse

from audit import CONTROL, round_trip
from parity import (
    WORK, SSAOp, SSAProgram, analyze, canonicalize_ssa,
    solve_tier_exact, emit_ir_from_ssa, verify_and_score_ir,
)

OWNER, BORN, LAST, _ = analyze(CONTROL)
BY_ROOT = defaultdict(list)
READERS = defaultdict(list)

for value, root in OWNER.items():
    BY_ROOT[root].append(value)
for step, op in enumerate(CONTROL.ops):
    if op.code == "mul":
        for source in op.srcs:
            READERS[source].append(step)
PACKETS = dict((value, tuple(readers)) for value, readers in READERS.items())


def stages(count):
    for u, reads in PACKETS.items():
        for v, middle in PACKETS.items():
            if OWNER[u] == OWNER[v] or reads[0] >= middle[0]:
                continue
            if count == 2:
                yield ((u, reads), (v, middle))
                continue
            # Existing staging groups can already separate the first and third packets.
            for later in BY_ROOT[OWNER[u]]:
                if later != u and later in PACKETS:
                    if middle[0] < PACKETS[later][0] and max(reads) < PACKETS[later][0]:
                        yield ((u, reads), (v, middle), (later, PACKETS[later]))
            # Or split one group at each reader after the other root's first packet.
            for cut in range(1, len(reads)):
                if middle[0] < reads[cut]:
                    yield ((u, reads[:cut]), (v, middle), (u, reads[cut:]))


def candidates(count, late_only):
    for route in stages(count):
        stage_zero = route[0][1][0]
        if late_only and stage_zero < 80:
            continue
        left, right = (OWNER[s] for s, _ in route[:2])
        # Avoid encoding a stage from the very capture whose entire consumer
        # packet is supposed to be removed.
        doomed = {s for s, readers in route if readers == PACKETS[s] and s >= 32}
        for u in BY_ROOT[left]:
            for v in BY_ROOT[right]:
                if u in doomed or v in doomed:
                    continue
                first = max(BORN[u], BORN[v]) + 1
                last = min(stage_zero, LAST[u], LAST[v])
                if first > last:
                    continue
                # Include the two ends and capture seams between them.
                gaps = {first, last}
                gaps.update(i for i in range(first, last) if CONTROL.ops[i].code == "copy")
                for anchor in BY_ROOT[right]:
                    if anchor in doomed or BORN[anchor] >= stage_zero:
                        continue
                    for gap in sorted(gaps):
                        yield route, gap, u, v, anchor


def build(case, classical=False, decoder_slots=None):
    route, gap, u, v, anchor = case
    base = 32 + len(CONTROL.ops)
    scheduled = defaultdict(list)
    edge = {}
    if not classical:
        scheduled[gap].append(SSAOp("add", base, (u, v)))
    if decoder_slots is None:
        decoder_slots = tuple(readers[0] for _, readers in route)
    for stage, ((source, readers), slot) in enumerate(zip(route, decoder_slots), start=1):
        decoded = base + stage
        if classical:
            op = SSAOp("copy", decoded, (u if stage % 2 else anchor,))
        else:
            op = SSAOp("sub", decoded, (base, anchor if stage == 1 else decoded-1))
        scheduled[slot].append(op)
        for read in readers:
            edge[read, source] = decoded
    ops = []
    for i, op in enumerate(CONTROL.ops):
        ops.extend(scheduled.get(i, ()))
        srcs = tuple(edge.get((i, s), s) for s in op.srcs)
        ops.append(SSAOp(op.code, op.dest, srcs))
    return canonicalize_ssa(SSAProgram(ops, CONTROL.outputs))


def batch(cases, cap):
    return [(case, *round_trip(build(case), cap)) for case in cases]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("stages", type=int, choices=(2, 3))
    parser.add_argument("--late-only", action="store_true")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--skip", type=int, default=0)
    parser.add_argument("--incumbent", type=int)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    unique = {}
    for case in candidates(args.stages, args.late_only):
        trace = build(case)
        unique.setdefault(tuple(trace.ops), case)
    menu = sorted(unique.items(), key=lambda item: (
        len(item[0]),
        sum(b[1][0]-a[1][-1] for a,b in zip(item[1][0], item[1][0][1:])),
        item[1][0][0][1][0]-item[1][1],
        item[1],
    ))
    print("menu", len(menu), flush=True)
    stop = None if args.limit is None else args.skip + args.limit
    menu = [case for _, case in menu[args.skip:stop]]
    size = 24
    batches = [menu[i:i+size] for i in range(0, len(menu), size)]
    histogram = Counter()
    best = args.incumbent if args.incumbent is not None else 10**9
    completed = 0
    label = f"stages{args.stages}"
    if args.late_only:
        label += "-late"
    if args.skip:
        label += f"-from-{args.skip}"
    cap = best - 1 if args.incumbent is not None else (685 if args.stages == 2 else 695)
    with ProcessPoolExecutor(args.workers) as pool:
        for records in pool.map(batch, batches, [cap]*len(batches)):
            for case, bound, witness, closed in records:
                completed += 1
                histogram[bound] += 1
                if not closed and bound < best:
                    print("open", case, bound, None if witness is None else witness[0], flush=True)
                if witness is None:
                    continue
                score, ir, exact = witness
                if score >= best:
                    continue
                (WORK/f"{label}.ir").write_text(ir)
                paired = build(case, classical=True)
                a2, s2, e2 = solve_tier_exact(paired, max_tier=8, time_limit=3)
                if a2:
                    paired_ir = emit_ir_from_ssa(paired, a2)
                    assert verify_and_score_ir(paired_ir) == s2
                    (WORK/f"{label}-paired.ir").write_text(paired_ir)
                best = score
                print("best", completed, case, score, "exact 8 tiers", exact,
                      "paired", s2, e2, flush=True)
            if completed % (size*16) == 0:
                print("progress", completed, "min bound", min(histogram), "best", best, flush=True)
    print("done", completed, "min bound", min(histogram, default=None), "best", best,
          "histogram", sorted(histogram.items()), flush=True)


if __name__ == "__main__":
    main()
