"""Separate invalid tier allocations by reachability cuts in the ready-frontier DP."""
import argparse
from collections import Counter
from pathlib import Path
import sys
import time
from types import SimpleNamespace

from ortools.sat.python import cp_model

from graph_path import enumerate_graph, tier_master
from frontier import WORK, Window, bits, ea


def oracle(layers, tiers, tier_count):
    """Return overloaded cut rows on forward/reverse separators, or one feasible path."""
    masks = [sum(1<<v for v,t in enumerate(tiers) if t == j)
             for j in range(tier_count)]
    failures = []
    for layer in layers:
        failed = {}
        for i, (_, live) in enumerate(layer):
            overloads = tuple((t, live) for t, mask in enumerate(masks)
                              if (live & mask).bit_count() > 2*t+1)
            if overloads:
                failed[i] = overloads
        failures.append(failed)

    reach = {0}
    forward = []
    history = [reach]
    for layer, failures_at_depth in zip(layers[1:], failures[1:]):
        next_reach = set()
        for i, parents in enumerate(layer.values()):
            if not any(p in reach for p in parents):
                continue
            if i in failures_at_depth:
                forward.append(failures_at_depth[i])
            else:
                next_reach.add(i)
        reach = next_reach
        history.append(reach)
    if reach:
        i = min(reach)
        order = []
        for depth in reversed(range(1, len(layers))):
            ((done, _), parents) = list(layers[depth].items())[i]
            i = next(p for p in parents if p in history[depth-1])
            prev, _ = list(layers[depth-1])[i]
            order.append((done ^ prev).bit_length()-1)
        return list(reversed(order)), []

    reach = {0}
    reverse = []
    for depth in reversed(range(len(layers)-1)):
        possible = {p for i, parents in enumerate(layers[depth+1].values())
                    if i in reach for p in parents}
        reverse.extend(failures[depth][i] for i in possible & failures[depth].keys())
        reach = possible - failures[depth].keys()
    layer_cuts = [list(row.values()) for row, layer in zip(failures,layers)
                  if len(layer) == len(row)]
    return None, [forward, reverse, *layer_cuts]


def solve(args):
    pg, addresses = ea.parse_ir_to_ssa(args.anchor.read_text())
    n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    control = [ea.addr_cost(addresses[v])-1 for v in range(n)]
    left, right = map(int, args.window.split(':'))
    win = Window(pg, left, right)
    try:
        layers = enumerate_graph(win, args.nodes, args.band, {})
    except OverflowError as exc:
        print('NODE_CAP', exc, flush=True)
        return
    print('graph', sum(map(len, layers)), max(map(len, layers)), flush=True)
    model, x, fixed = tier_master(win, args, layers)
    if model is None:
        return

    row_flags = {}
    separator_keys = set()

    def record(cut):
        # A clause requires a frontier in the separator to clear all the tiers
        # that overflow there in the rejected allocation. Other tier rows can
        # be learned later. Implied terms are removed within each separator.
        unique = []
        for term in sorted(set(cut), key=lambda p:(len(p), sum(m.bit_count() for _,m in p))):
            if any(all(any(s == t and a & b == a for t,b in term)
                       for s,a in existing) for existing in unique):
                continue
            unique.append(term)
        key = frozenset(unique)
        if key in separator_keys:
            return
        separator_keys.add(key)
        flags = []
        for term in unique:
            flag = model.new_bool_var('clear_frontier')
            for row in term:
                if row not in row_flags:
                    t, live = row
                    row_flag = model.new_bool_var('fits_tier')
                    model.add(sum(x[v][t] for v in bits(live)) <= 2*t+1).only_enforce_if(row_flag)
                    row_flags[row] = row_flag
                model.add_implication(flag, row_flags[row])
            flags.append(flag)
        model.add_bool_or(flags)

    t0 = time.monotonic()
    attempts = 0
    lengths = Counter()
    while time.monotonic()-t0 < args.seconds:
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = max(0.1,args.seconds-(time.monotonic()-t0))
        solver.parameters.num_search_workers = args.workers
        solver.parameters.random_seed = 382
        status = solver.solve(model)
        if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            print('status', solver.status_name(status), attempts, len(separator_keys), len(row_flags),
                  round(time.monotonic()-t0, 2), sorted(lengths.items()), flush=True)
            return
        tiers = [next(t for t,b in enumerate(row) if solver.value(b)) for row in x]
        order, cuts = oracle(layers, tiers, args.tiers)
        attempts += 1
        if order is not None:
            reordered = win.reorder(order)
            tier_order = [tiers[v]+1 for v in range(32)] + [tiers[op.dest]+1 for op in
                pg.ops[:left] + [pg.ops[left+i] for i in order] + pg.ops[right:]]
            rn, rb, re, rr, _, _ = ea.extract_liveness_and_cliques(reordered)
            alloc = ea.color_tiers_fast(rn, rb, re, rr, tier_order)
            ir = ea.emit_ir_from_ssa(reordered, alloc)
            score = ea.verify_and_score_ir(ir)
            assert score <= args.cap
            args.output.write_text(ir)
            print('witness', score, order, attempts, len(separator_keys), flush=True)
            return
        old = len(separator_keys)
        assert all(cuts)
        for cut in sorted(cuts,key=len)[:args.cuts]:
            lengths[len(cut)] += 1
            record(cut)
        assert len(separator_keys) > old
        if attempts % 10 == 0:
            print('progress', attempts, len(separator_keys), len(row_flags),
                  round(time.monotonic()-t0, 2), flush=True)
    print('status TIMEOUT', attempts, len(separator_keys), len(row_flags),
          round(time.monotonic()-t0, 2), sorted(lengths.items()), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('window')
    parser.add_argument('--anchor', type=Path, default=WORK/'control.ir')
    parser.add_argument('--output', type=Path, default=WORK/'sep.ir')
    parser.add_argument('--cap', type=int, default=664)
    parser.add_argument('--tiers', type=int, default=7)
    parser.add_argument('--nodes', type=int, default=100000)
    parser.add_argument('--band', type=int, default=0)
    parser.add_argument('--seconds', type=int, default=45)
    parser.add_argument('--workers', type=int, default=2)
    parser.add_argument('--dual', action='store_true')
    parser.add_argument('--cuts', type=int, default=3)
    solve(parser.parse_args())
