"""Single k-boundary traversal with fixed arithmetic and copy dependencies."""
import argparse
from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path
import random
import sys
import time

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[2]
sys.path[:0] = [str(ROOT.parent), str(next(ROOT.glob("attempts/attempt_0075*/work")))]
import exact_alloc as alloc

base, _ = alloc.parse_ir_to_ssa((WORK / "control.ir").read_text())
ops = base.ops
tags = alloc.decompile_semantics(base)
producer = {op.dest: i for i, op in enumerate(ops)}
deps = [tuple(producer[src] for src in op.srcs if src in producer) for op in ops]
uses = defaultdict(list)
for i, op in enumerate(ops):
    for src in op.srcs:
        tag = tags[src]
        if tag[0] in ("A", "B"):
            uses[tag].append(i)
assert all(sum(ops[i].code == "mul" for i in set(steps)) == 4 for steps in uses.values())
products = [i for i, op in enumerate(ops) if op.code == "mul"]
panels = [products[i:i+4] for i in range(0, len(products), 4)]
assert all(len({tags[ops[i].dest][2] for i in p}) == 1 for p in panels)

def release(order):
    pos = {i: p for p, i in enumerate(order)}
    return [(tag, max(steps), last) for tag, steps in uses.items()
            if (last := max(pos[i] for i in steps)) < max(steps)]

def emit(lo, hi, ordered, mode):
    """Map traversal to a stable dependency order within the two panels."""
    pending = set(range(lo, hi))
    schedule = []
    ordinal = dict(zip(ordered, sorted(ordered)))
    def add(i):
        if i in pending:
            for d in deps[i]:
                add(d)
            schedule.append(i)
            pending.remove(i)
    def ready_adds():
        for i in sorted(pending):
            if ops[i].code == "add" and all(d not in pending for d in deps[i]):
                add(i)
    for i in ordered:
        if mode == "eager":
            ready_adds()
        if mode in ("lazy", "baseline"):
            for j in range(lo, ordinal[i]):
                if j in pending and ops[j].code in (("add", "copy") if mode == "baseline" else ("add",)):
                    if all(d not in pending for d in deps[j]):
                        add(j)
        add(i)
    for i in sorted(pending):
        add(i)
    return (*range(lo), *schedule, *range(hi, len(ops)))

def tasks(family):
    for b, (left, right) in enumerate(zip(panels, panels[1:])):
        if tags[ops[left[0]].dest][2] == tags[ops[right[0]].dest][2]:
            continue
        lo = 0 if b == 0 else panels[b-1][-1]+1
        hi = panels[b+1][-1]+1
        while hi < len(ops) and ops[hi].code == "add":
            hi += 1
        original = left + right
        if family == "tail":
            # Advance a right-panel prefix before the final left product, or
            # advance the right panel's last use before a left-panel suffix.
            options = [(left[:a]+right[:z]+left[a:]+right[z:])
                       for a in range(1,4) for z in range(1,5)]
            options += [left[:a]+[right[-1]]+left[a:]+right[:-1] for a in range(4)]
        else:
            # Match row pairs across k, using a column-completion block
            # for unmatched rows and varying the orientation of each pair.
            row = lambda i: tags[ops[i].dest][1]//4
            lr = {row(i): i for i in left}
            rr = {row(i): i for i in right}
            options = []
            for rows in permutations(range(4)):
                for width in (1,2,3,4):
                    for mask in range(1 << width):
                        paired = [i for j,r in enumerate(rows[:width]) for i in
                                  ((rr[r], lr[r]) if mask>>j&1 else (lr[r], rr[r]))]
                        rest = set(rows[width:])
                        tail = [i for i in original if row(i) in rest]
                        options.extend((paired+tail, tail+paired))
        for order in options:
            if order != original:
                for mode in ("lazy", "baseline", "eager", "deferred"):
                    yield b, lo, hi, order, mode

def run(args):
    started = time.monotonic()
    probes = list(tasks(args.family))
    if args.family != "tail":
        random.Random(214).shuffle(probes)
    tested = Counter()
    seen = set()
    best = (10**9, 0)
    for b, lo, hi, order, mode in probes:
        if len(seen) >= args.limit or time.monotonic() - started >= args.seconds:
            break
        full = emit(lo, hi, order, mode)
        earlier = release(full)
        if not earlier or full in seen or full == tuple(range(len(ops))):
            continue
        assert [i for i in full[lo:hi] if ops[i].code == "mul"] == order
        seen.add(full)
        trace = alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in full], base.outputs))
        address, cost, exact = alloc.solve_tier_exact(trace, max_tier=7, time_limit=0.35)
        tested["optimal" if exact else "unresolved"] += 1
        if address:
            ir = alloc.emit_ir_from_ssa(trace, address)
            assert alloc.verify_and_score_ir(ir) == cost
            tested[cost] += 1
            gain = max(before-after for _, before, after in earlier)
            if (cost, -gain) < best:
                best = (cost, -gain)
                (WORK / f"{args.prefix}.ir").write_text(ir)
                (WORK / f"{args.prefix}.order").write_text(" ".join(map(str, full))+"\n")
                print("BEST", cost, "seam", b, "window", (lo, hi), order, mode, earlier, "exact", exact, flush=True)
        if len(seen) % 100 == 0:
            print("progress", len(seen), best, flush=True)
    print("DONE", len(seen), best, dict(tested), flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("family", choices=("tail", "paired"))
    parser.add_argument("prefix")
    parser.add_argument("--limit", type=int, default=1000000)
    parser.add_argument("--seconds", type=float, default=80)
    run(parser.parse_args())
