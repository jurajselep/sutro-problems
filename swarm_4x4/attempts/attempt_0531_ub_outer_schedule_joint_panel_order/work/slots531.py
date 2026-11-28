"""Joint instruction-slot and physical-tier feasibility at one inner-index seam."""
from collections import defaultdict
from pathlib import Path
from types import SimpleNamespace
import argparse
import sys

from ortools.sat.python import cp_model
from panel531 import W, ROOT, base, ea, deps, ops, products, releases, heavy, tags, identity, recolor

sys.path.insert(0, str(next(ROOT.glob("attempts/attempt_0443*/work"))))
from exchange import build, Window

def solve(lo, seam, hi, enter, anchors, cap, seconds, target=None, turn=False):
    n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(base)
    _, addresses = ea.parse_ir_to_ssa((W / "control.ir").read_text())
    tiers = [ea.addr_cost(addresses[v]) for v in range(n)]
    all_ends = defaultdict(list)
    for i, op in enumerate(ops):
        for v in set(op.srcs):
            all_ends[v].append(i)
    win = Window(base, lo, hi)
    settings = SimpleNamespace(cap=cap, tiers=(n+2)//2, dual=True, step=n, radius=n)
    # At most |entry|+|window| values can coexist inside. The dispatch peak
    # still bounds the exterior. All higher tier classes can merge into
    # the first tier whose individual capacity reaches this bound.
    peak = max(win.entry.bit_count() + hi-lo, max(x.bit_count() for x in win.exterior))
    settings.tiers = (peak + 2) // 2
    model, choices = build(settings, base, tiers, [win], [])
    if model is None:
        return "PRICED_OUT"
    move = set(range(lo, hi))
    pos = {i: model.new_int_var(lo+1, hi, f"p{i}") for i in move}
    model.add_all_different(pos.values())
    for i in move:
        for d in deps[i] & move:
            model.add(pos[d] < pos[i])
    right = [i for i in products if seam <= i < hi]
    for i in right:
        if i != enter:
            model.add(pos[enter] < pos[i])
    flags = []
    for anchor in anchors:
        flag = model.new_bool_var(f"handoff{anchor}")
        model.add(pos[anchor] < pos[enter]).only_enforce_if(flag)
        flags.append(flag)
    if anchors:
        model.add_bool_or(flags)
    left = [i for i in products if lo <= i < seam]
    last_left = model.new_int_var(lo+1, hi, "last_left")
    model.add_max_equality(last_left, [pos[i] for i in left])
    if turn:
        model.add(last_left == pos[anchors[0]])
        model.add(last_left < pos[enter])
    else:
        model.add(pos[enter] < last_left)

    earlier = []
    if target is None:
        tracked_reads = list(heavy.values())
    else:
        tracked_reads = [[i for i, op in enumerate(ops) if any(tags[v] == target for v in op.srcs)]]
        assert len([i for i in tracked_reads[0] if i in products]) == 4
    for uses in tracked_reads:
        if uses[-1] not in move:
            continue
        flag = model.new_bool_var(f"released{uses[-1]}")
        earlier.append(flag)
        for i in uses:
            if i in move:
                model.add(pos[i] <= uses[-1]).only_enforce_if(flag)
    model.add_bool_or(earlier)

    local = win.entry | sum(1 << ops[i].dest for i in move)
    intervals = defaultdict(list)
    for v in range(n):
        if not local >> v & 1:
            continue
        start = pos.get(v-32, lo)
        if win.exit >> v & 1:
            stop = hi+1
        else:
            uses = [pos[i] for i in all_ends[v] if i in move]
            assert uses
            if len(uses) == 1:
                stop = uses[0]
            else:
                stop = model.new_int_var(lo+1, hi, f"end{v}")
                model.add_max_equality(stop, uses)
        for tier, flag in choices[v].items():
            size = model.new_int_var(1, hi+1-lo, f"span{v}_{tier}")
            intervals[tier].append(model.new_optional_interval_var(start, size, stop, flag, f"iv{v}_{tier}"))
    for tier, group in intervals.items():
        model.add_cumulative(group, [1]*len(group), 2*tier-1)
    for i, slot in pos.items():
        model.add_hint(slot, i+1)
    for v, choice in enumerate(choices):
        for t, flag in choice.items():
            model.add_hint(flag, int(t == tiers[v]))
    solver = cp_model.CpSolver()
    solver.parameters.random_seed = 531
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = seconds
    result = solver.solve(model)
    status = solver.status_name(result)
    print("STATUS", status, "branches", solver.num_branches, "seconds", solver.wall_time, flush=True)
    if result not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return status
    order = identity[:lo] + tuple(sorted(move, key=lambda i: solver.value(pos[i]))) + identity[hi:]
    where = {i: j for j, i in enumerate(order)}
    early = [(uses[-1], max(where[i] for i in uses)) for uses in tracked_reads
             if max(where[i] for i in uses) < uses[-1]]
    assert early
    pg = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order], base.outputs))
    n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    assigned = [next(t for t, flag in choice.items() if solver.value(flag)) for choice in choices]
    assigned = assigned[:32] + [assigned[ops[i].dest] for i in order]
    physical = ea.color_tiers_fast(n, birth, end, reads, assigned)
    ir = ea.emit_ir_from_ssa(pg, physical)
    score = ea.verify_and_score_ir(ir)
    assert score <= cap
    print("WITNESS", score, early, releases(order), order[lo:hi], flush=True)
    key = f"slots-{lo}-{hi}-{enter}-{cap}"
    (W / f"{key}.ir").write_text(ir)
    (W / f"{key}.order").write_text(" ".join(map(str, order))+"\n")
    return status

def run(stage, cap, limit, budget):
    import random
    import time
    rng = random.Random(531)
    cases = []
    for seam in (19, 50, 80):
        for before, after in {0: [(6, 11)], 1: [(11, 16)], 2: [(16, 20)]}.get(stage, []):
            lo, hi = seam-before, seam+after
            for enter, (row, column, _) in products.items():
                if not seam <= enter < hi:
                    continue
                anchors = [i for i, (r, c, _) in products.items()
                           if lo <= i < seam and (r == row or c == column)]
                if anchors:
                    cases.append((lo, seam, hi, enter, anchors))
    if stage in (5, 6):
        for seam in (19, 50, 80):
            lo = seam-(8 if stage == 5 else 12)
            hi = seam+(14 if stage == 5 else 19)
            for enter, (row, column, _) in products.items():
                if not seam <= enter < hi:
                    continue
                anchors = [i for i, (r, c, _) in products.items()
                           if lo <= i < seam and (r, c) == (row, column)]
                if anchors:
                    assert len(anchors) == 1
                    cases.append((lo, seam, hi, enter, anchors))
    if stage == 4:
        indices = list(products)
        for p in (0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14):
            left = indices[4*p:4*p+4]
            right = indices[4*p+4:4*p+8]
            lo = left[0]-int(left[0] > 0 and ops[left[0]-1].code == "copy")
            seam = right[0]
            hi = right[-1]+1
            while hi < len(ops) and ops[hi].code == "add":
                hi += 1
            for enter in right:
                anchors = [i for i in left if products[i][0] == products[enter][0]]
                assert len(anchors) == 1
                cases.append((lo, seam, hi, enter, anchors))
    if stage == 3:
        cases = [(121, 127, 137, enter, []) for enter in (128, 129, 131, 132)]
    rng.shuffle(cases)
    started = time.monotonic()
    for case in cases:
        remaining = budget-(time.monotonic()-started)
        if remaining < 1:
            print("BUDGET", flush=True)
            break
        print("CASE", case, "CAP", cap, flush=True)
        status = solve(*case, cap, min(limit, remaining), target=("A", 1, 3) if stage == 3 else None, turn=stage in (5, 6))
        print("RESULT", case, status, flush=True)

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("stage", type=int)
    p.add_argument("cap", type=int)
    p.add_argument("limit", type=float)
    p.add_argument("budget", type=float)
    run(**vars(p.parse_args()))
