"""Compile the ready-frontier DP graph into an exact tier-constrained path model."""
import argparse
from collections import defaultdict
from pathlib import Path
import sys
from types import SimpleNamespace

from ortools.sat.python import cp_model

from frontier import WORK, SWARM, Window, bits, ea

sys.path.insert(0, str(next(SWARM.glob('attempts/attempt_0316*/work'))))
from mandatory_graph import cliques, windows_graph
from pricing import price


def enumerate_graph(win, node_cap, band, forced, extra=(), seams=()):
    layers = [{(0, win.initial): []}]
    before = defaultdict(int)
    for i,j in extra:
        before[j] |= 1 << i
    dividers = [0, *sorted(set(seams)), len(win.dest)]
    block_bounds = [(lo,hi) for lo,hi in zip(dividers,dividers[1:]) for _ in range(lo,hi)]
    for depth in range(len(win.dest)):
        following = defaultdict(list)
        for prev, (done, live) in enumerate(layers[-1]):
            for i, done2, live2 in win.neighbors(done, live):
                lo,hi = block_bounds[depth]
                if not lo <= i < hi:
                    continue
                if before[i] & ~done:
                    continue
                if band and abs(i-depth) > band:
                    continue
                if i in forced and forced[i] != depth:
                    continue
                if any(j != i and d == depth for j, d in forced.items()):
                    continue
                following[done2, live2].append(prev)
        layers.append(dict(following))
        if sum(map(len, layers)) > node_cap:
            raise OverflowError(sum(map(len, layers)))
    # A band or a forced position can produce dead ends. Remove them backwards.
    keep = set(range(len(layers[-1])))
    for depth in reversed(range(1, len(layers))):
        layers[depth] = {key: prev for i, (key, prev) in enumerate(layers[depth].items())
                         if i in keep}
        keep = {p for prev in layers[depth].values() for p in prev}
        mapping = {old: new for new, old in enumerate(sorted(keep))}
        layers[depth] = {key: [mapping[p] for p in prev] for key, prev in layers[depth].items()}
    return layers


def maximize_cliques(rows):
    maximal = []
    for row in sorted(set(rows), key=int.bit_count, reverse=True):
        if not any(row & big == row for big in maximal):
            maximal.append(row)
    return maximal


def tier_master(win, args, layers=None, extra=()):
    pg, left, right = win.pg, win.left, win.right
    n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    trace = SimpleNamespace(n=n, birth=birth, end=end, reads=reads, pg=pg, m=len(pg.ops))
    dividers = []
    if layers:
        may_precede = [0] * len(win.dest)
        for layer in layers:
            intersection = (1 << n)-1
            for done, live in layer:
                intersection &= live
                for i in bits(done):
                    may_precede[i] |= win.full ^ done
            dividers.append(intersection)
        extra = [(j,i) for i, options in enumerate(may_precede)
                 for j in bits(win.full ^ options) if i != j]
    edges = [(left+i,left+j) for i,j in extra]
    fixed = maximize_cliques([*win.outside, *dividers, *cliques(windows_graph(trace, left, right, edges))])
    caps = [2*t+1 for t in range(args.tiers)]
    prices = {}
    slack = None
    excess = None
    if args.dual:
        floor, excess, priced = price(reads, {row: caps for row in fixed})
        slack = args.cap*1024 - floor
        print('dual', floor/1024, 'slack', slack/1024, 'rows', len(priced), flush=True)
        if slack < 0:
            print('status DUAL_INFEASIBLE', flush=True)
            return None, None, fixed
        prices = {(row,t-1): weight for row,t,_,weight in priced}

    model = cp_model.CpModel()
    x = []
    terms = []
    for v in range(n):
        row = []
        for t in range(args.tiers):
            if excess is not None and excess[v][t] > slack:
                row.append(model.new_constant(0))
            else:
                var = model.new_bool_var(f't_{v}_{t}')
                row.append(var)
                if excess is not None and excess[v][t]:
                    terms.append(excess[v][t]*var)
        model.add_exactly_one(row)
        x.append(row)
    model.add(sum(reads[v]*(t+1)*x[v][t] for v in range(n) for t in range(args.tiers)) <= args.cap)
    for row in fixed:
        values = list(bits(row))
        for t, capacity in enumerate(caps):
            load = sum(x[v][t] for v in values)
            if len(values) > capacity:
                model.add(load <= capacity)
            if (row,t) in prices:
                p = prices[row,t]
                if slack < capacity*p:
                    model.add(load >= capacity - slack//p)
                terms.append(p*(capacity-load))
    if slack is not None:
        model.add(sum(terms) <= slack)
    return model, x, fixed


def solve(args):
    pg, addresses = ea.parse_ir_to_ssa(args.anchor.read_text())
    n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    tiers = [ea.addr_cost(addresses[v]) for v in range(n)]
    left, right = map(int, args.window.split(':'))
    win = Window(pg, left, right)
    forced = {int(i)-left: int(d)-left for i,d in (x.split(':') for x in args.force)}
    extra = [(int(i)-left, int(j)-left) for i,j in (x.split(':') for x in args.before)]
    for prefix in args.prefix:
        extra.extend((i,j) for i in bits(prefix) for j in bits(win.full ^ prefix))
    try:
        layers = enumerate_graph(win, args.nodes, args.band, forced, extra,
                                 [s-left for s in args.seam])
    except OverflowError as exc:
        print('NODE_CAP', exc, flush=True)
        return
    width = max(mask.bit_count() for mask in [*win.outside, *(live for l in layers for _,live in l)])
    print('graph', len(win.dest), sum(map(len, layers)), max(map(len, layers)), 'width', width, flush=True)
    if not layers[-1]:
        print('EMPTY_GRAPH', flush=True)
        return

    model, x, fixed = tier_master(win, args, layers)
    if model is None:
        return

    if args.fix_exterior:
        relevant = set(bits(win.initial)) | set(win.dest)
        for v in set(range(n)) - relevant:
            model.add(x[v][tiers[v]-1] == 1)

    projected = [sum(1 << v for v,row in enumerate(x)
                     if row[t].proto.domain[1]) for t in range(args.tiers)]
    fixed_per_tier = [maximize_cliques(row & eligible for row in fixed)
                      for eligible in projected]
    shared = defaultdict(list)
    previous = [model.new_constant(1)]
    path_layers = []
    identity = all(i == d for i,d in forced.items()) and all(i < j for i,j in extra)
    for depth, layer in enumerate(layers[1:], start=1):
        active = [model.new_bool_var(f'f_{depth}_{i}') for i in range(len(layer))]
        model.add_exactly_one(active)
        path_layers.append(active)
        all_live = 0
        mandatory = (1 << n) - 1
        for flag, ((done, live), parents) in zip(active, layer.items()):
            model.add_bool_or([flag.negated(), *(previous[p] for p in parents)])
            all_live |= live
            mandatory &= live
            if identity:
                model.add_hint(flag, int(done == (1 << depth)-1))
        previous = active
        if depth == len(win.dest):
            continue
        if args.shared:
            for flag, (_, live) in zip(active, layer):
                for t, eligible in enumerate(projected):
                    row = live & eligible
                    if row.bit_count() > 2*t+1:
                        shared[t,row].append(flag)
            continue
        if args.direct:
            for flag, (_, live) in zip(active, layer):
                values = list(bits(live))
                if any(live & row == live for row in fixed):
                    continue
                for t in range(args.tiers):
                    if len(values) > 2*t+1:
                        model.add(sum(x[v][t] for v in values) <= 2*t+1).only_enforce_if(flag)
            continue
        must = list(bits(mandatory))
        pairs = [[] for _ in range(args.tiers)]
        for v in bits(all_live ^ mandatory):
            present = model.new_bool_var(f'l_{depth}_{v}')
            choices = [flag for flag, (_, live) in zip(active, layer) if live >> v & 1]
            model.add(present == sum(choices))
            uses = [model.new_bool_var(f'a_{depth}_{v}_{t}') for t in range(args.tiers)]
            model.add(sum(uses) == present)
            for t, z in enumerate(uses):
                model.add_implication(z, x[v][t])
                pairs[t].append(z)
        for t, subset in enumerate(pairs):
            if all_live.bit_count() > 2*t+1:
                model.add(sum(x[v][t] for v in must) + sum(subset) <= 2*t+1)

    for (t,row), flags in shared.items():
        if any(row & fixed_row == row for fixed_row in fixed_per_tier[t]):
            continue
        load = sum(x[v][t] for v in bits(row))
        if len(flags) == 1:
            model.add(load <= 2*t+1).only_enforce_if(flags[0])
        else:
            fits = model.new_bool_var('fits_projected')
            model.add(load <= 2*t+1).only_enforce_if(fits)
            model.add_bool_and([flag.negated() for flag in flags]).only_enforce_if(fits.negated())

    for v, row in enumerate(x):
        for t, b in enumerate(row, start=1):
            if b.proto.domain[0] != b.proto.domain[1]:
                model.add_hint(b, int(tiers[v] == t))
    print('model', len(fixed), len(model.proto.variables), len(model.proto.constraints), flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_search_workers = args.workers
    solver.parameters.random_seed = args.seed
    solver.parameters.log_search_progress = args.verbose
    status = solver.solve(model)
    print('status', solver.status_name(status), 'branches', solver.num_branches, 'seconds',
          round(solver.wall_time, 3), flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return
    done = 0
    order = []
    for layer, active in zip(layers[1:], path_layers):
        current = next(key[0] for key, flag in zip(layer, active) if solver.value(flag))
        changed = done ^ current
        assert changed.bit_count() == 1
        order.append(changed.bit_length()-1)
        done = current
    reordered = win.reorder(order)
    new_tiers = [next(t for t, b in enumerate(row, start=1) if solver.value(b)) for row in x]
    tier_order = new_tiers[:32] + [new_tiers[op.dest] for op in
                                 pg.ops[:left] + [pg.ops[left+i] for i in order] + pg.ops[right:]]
    rn, rb, re, rr, _, _ = ea.extract_liveness_and_cliques(reordered)
    alloc = ea.color_tiers_fast(rn, rb, re, rr, tier_order)
    ir = ea.emit_ir_from_ssa(reordered, alloc)
    score = ea.verify_and_score_ir(ir)
    assert score <= args.cap
    args.output.write_text(ir)
    print('witness', score, sum(e-b for b,e in zip(rb,re)), order, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('window')
    parser.add_argument('--anchor', type=Path, default=WORK/'control.ir')
    parser.add_argument('--output', type=Path, default=WORK/'path.ir')
    parser.add_argument('--cap', type=int, default=664)
    parser.add_argument('--tiers', type=int, default=7)
    parser.add_argument('--nodes', type=int, default=10000)
    parser.add_argument('--seconds', type=int, default=25)
    parser.add_argument('--workers', type=int, default=2)
    parser.add_argument('--band', type=int, default=0)
    parser.add_argument('--prefix', type=int, action='append', default=[])
    parser.add_argument('--seam', type=int, action='append', default=[])
    parser.add_argument('--before', action='append', default=[])
    parser.add_argument('--force', action='append', default=[])
    parser.add_argument('--seed', type=int, default=382)
    parser.add_argument('--dual', action='store_true')
    parser.add_argument('--shared', action='store_true')
    parser.add_argument('--direct', action='store_true')
    parser.add_argument('--fix-exterior', action='store_true')
    parser.add_argument('--verbose', action='store_true')
    solve(parser.parse_args())
