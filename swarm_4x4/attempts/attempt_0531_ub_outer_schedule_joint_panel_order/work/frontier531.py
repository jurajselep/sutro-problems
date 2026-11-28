"""Intersect each first-crossing branch with exact tier capacities on ready frontiers."""
from collections import defaultdict
from types import SimpleNamespace
import argparse
import sys

from ortools.sat.python import cp_model
from panel531 import W, ROOT, base, ea, identity, ops, products, tags

sys.path.insert(0, str(next(ROOT.glob("attempts/attempt_0468*/work"))))
from zipper468 import Window, bits, build, filter_graph, price_prune
from exchange import cliques

def unavoidable_pair_cliques(win, layers, edges):
    """A pair is mandatory if every path encounters it at some frontier."""
    n = len(win.reads)
    pair_number = {(u,v): u*n+v for u in range(n) for v in range(u+1,n)}
    memo = {}

    def pairs(live):
        if live not in memo:
            values = list(bits(live))
            memo[live] = sum(1 << pair_number[u,v] for i,u in enumerate(values) for v in values[i+1:])
        return memo[live]

    labels = {0: pairs(win.entry)}
    for layer in layers[1:]:
        successors = {}
        for done, guaranteed in labels.items():
            for _, there in edges[done]:
                successors[there] = successors[there] & guaranteed if there in successors else guaranteed
        labels = {done: successors[done] | pairs(live) for done,live in layer.items()}
    mandatory = labels[win.full]
    for row in win.exterior:
        mandatory |= pairs(row)
    adjacency = [0] * n
    for place in bits(mandatory):
        u,v = divmod(place,n)
        adjacency[u] |= 1 << v
        adjacency[v] |= 1 << u
    # In an interval graph, pairwise overlap implies simultaneous occupancy.
    return list(cliques(adjacency))


def test(enter, cap, seconds, pair_cliques=False, split=None, second=None, staging=None, lo=121):
    hi = 137
    win = Window(base, lo, hi)
    left, right = [tuple(i for i in products if a <= i < b) for a,b in ((lo,127),(127,hi))]
    left_mask = sum(1 << (i-lo) for i in left)
    enter_mask = 1 << (enter-lo)
    input_reads = [i for i, op in enumerate(ops) if any(tags[v] == ("A",1,3) for v in op.srcs)]
    assert sum(i in products for i in input_reads) == 4
    deadline = input_reads[-1] - lo
    reads_mask = sum(1 << (i-lo) for i in input_reads if lo <= i < hi)
    precedence = [(enter,j) for j in right if j != enter]
    if second is not None:
        precedence.extend((second, j) for j in right if j not in (enter, second))
    if split:
        last, crossing_count = split
        last_mask = 1 << (last-lo)
        right_mask = sum(1 << (i-lo) for i in right)
        precedence.extend((i,last) for i in left if i != last)
    if staging is not None:
        precedence.append((124,127) if staging == "after" else (127,124))
    original = win.graph(40000, precedence)

    def allowed(depth, done):
        if split:
            count = (done & right_mask).bit_count()
            if (done & last_mask and count < crossing_count) or (not done & last_mask and count > crossing_count):
                return False
        return ((done & left_mask != left_mask or done & enter_mask)
                and (depth != deadline or done & reads_mask == reads_mask))

    if original is None:
        return "GRAPH_CAPPED"
    selected = filter_graph(original, allowed)
    if selected is None:
        return "NO_PATH"
    peak = max(ea.extract_liveness_and_cliques(base)[-1],
               max(live.bit_count() for layer in selected[0] for live in layer.values()))
    tiers = (peak+2)//2
    for _ in range(4):
        before = len(selected[1])
        if pair_cliques:
            rows = unavoidable_pair_cliques(win, *selected)
            win.exterior.extend(row for row in rows if row not in win.exterior)
        selected = price_prune(win, selected, tiers, cap)
        if selected is None:
            return "PRICED_OUT"
        if len(selected[1]) == before:
            break
    layers, edges = selected
    _, addresses = ea.parse_ir_to_ssa((W / "control.ir").read_text())
    dispatch = [ea.addr_cost(addresses[v]) for v in range(len(addresses))]
    settings = SimpleNamespace(cap=cap, tiers=tiers, dual=True, step=tiers, radius=len(dispatch))
    model, choices = build(settings, base, dispatch, [win], [selected])
    if model is None:
        return "PRICED_OUT"

    if pair_cliques:
        for row in rows:
            for tier in range(1,tiers+1):
                relevant = [choices[v][tier] for v in bits(row) if tier in choices[v]]
                if len(relevant) > 2*tier-1:
                    model.add(sum(relevant) <= 2*tier-1)

    visited = {done: model.new_bool_var(f"done_{done}") for layer in layers for done in layer}
    for layer in layers:
        model.add_exactly_one(visited[done] for done in layer)
    rows = defaultdict(list)
    for layer in layers:
        for done, live in layer.items():
            if done in edges:
                model.add_bool_or([~visited[done], *(visited[there] for _,there in edges[done])])
            for tier in range(1,tiers+1):
                relevant = tuple(v for v in bits(live) if tier in choices[v])
                if len(relevant) > 2*tier-1:
                    rows[tier, relevant].append(visited[done])
    for (tier, values), flags in rows.items():
        # For a fixed clique, at most one implication is needed per
        # selected frontier that contains its tier-eligible values.
        limit = model.add(sum(choices[v][tier] for v in values) <= 2*tier-1)
        if len(flags) == 1:
            limit.only_enforce_if(flags[0])
        else:
            active = model.new_bool_var("")
            for flag in flags:
                model.add_implication(flag, active)
            limit.only_enforce_if(active)
    solver = cp_model.CpSolver()
    solver.parameters.random_seed = 531
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = seconds
    result = solver.solve(model)
    status = solver.status_name(result)
    print("TERMINAL", status, solver.wall_time, len(visited), len(rows), flush=True)
    if result not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return status
    order = []
    previous = 0
    for layer in layers[1:]:
        done = next(done for done in layer if solver.value(visited[done]))
        order.append((done ^ previous).bit_length()-1)
        previous = done
    pg = win.reorder(order)
    order = identity[:lo] + tuple(i+lo for i in order) + identity[hi:]
    where = {i:j for j,i in enumerate(order)}
    assert max(where[i] for i in input_reads) < input_reads[-1]
    n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    tier = [next(t for t,b in row.items() if solver.value(b)) for row in choices]
    tier = tier[:32] + [tier[ops[i].dest] for i in order]
    addresses = ea.color_tiers_fast(n,birth,end,reads,tier)
    ir = ea.emit_ir_from_ssa(pg,addresses)
    score = ea.verify_and_score_ir(ir)
    assert score <= cap
    print("WITNESS", score, order[lo:hi], flush=True)
    (W / f"frontier-{enter}-{cap}.ir").write_text(ir)
    (W / f"frontier-{enter}-{cap}.order").write_text(" ".join(map(str,order))+"\n")
    return status

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("cap", type=int)
    parser.add_argument("seconds", type=float)
    parser.add_argument("--pair-cliques", action="store_true")
    parser.add_argument("--slices", action="store_true")
    parser.add_argument("--second-crossing", action="store_true")
    parser.add_argument("--staging-split", action="store_true")
    parser.add_argument("--lo", type=int, default=121)
    args = parser.parse_args()
    cases = ([(enter, (last, count)) for enter in (128,129) for last in (121,125) for count in range(1,5)]
             if args.slices else [(enter, None) for enter in (128,132,131,129)])
    cases = [(enter,split,None) for enter,split in cases]
    if args.second_crossing:
        cases = [(128, (125,count), second) for count in (2,4) for second in (129,131,132)]
    cases = [(enter, split, second, None) for enter, split, second in cases]
    if args.staging_split:
        cases = [(128, (125,2), 129, stage) for stage in ("before","after")]
    for enter, split, second, stage in cases:
        print("CASE", enter, split, second, stage, args.cap, flush=True)
        outcome = test(enter, args.cap, args.seconds, args.pair_cliques, split, second, stage, args.lo)
        print("RESULT", enter, split, second, stage, outcome, flush=True)
