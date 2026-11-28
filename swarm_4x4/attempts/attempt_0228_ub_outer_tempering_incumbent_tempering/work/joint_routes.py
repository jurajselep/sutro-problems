"""Joint input-capture templates, output reassociation, and exact tier coloring."""
from collections import defaultdict
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
import argparse
import random
import time

import adjoint_a as base
from exact_alloc import (
    ALL_15_TREES, SSAOp, SSAProgram, parse_ir_to_ssa, decompile_semantics,
    canonicalize_ssa, color_tiers_fast, extract_liveness_and_cliques,
    emit_ir_from_ssa, verify_and_score_ir,
)
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp, linprog
from scipy.sparse import coo_matrix


@dataclass(frozen=True)
class Pattern:
    ops: tuple
    intervals: tuple  # (value id, birth, last read, read count)
    routes: tuple = ()
    output: int = -1


def make_pattern(ops, external, reads, routes=(), output=-1):
    ends = defaultdict(list)
    for value, slot in reads:
        ends[value].append(slot)
    for tick, op in ops:
        for src in op.srcs:
            if src >= 0:
                ends[src].append(tick)
    lives = []
    for value, birth in (*external, *((op.dest, t) for t, op in ops)):
        assert ends[value] and birth < min(ends[value])
        lives.append((value, birth, max(ends[value]), len(ends[value])))
    return Pattern(tuple(ops), tuple(lives), tuple(routes), output)


class Trace:
    def __init__(self, text):
        self.program, _ = parse_ir_to_ssa(text)
        self.owners = decompile_semantics(self.program)
        self.fixed = [[] for _ in range(48)]
        self.uses = [[] for _ in range(32)]
        self.mul = [[] for _ in range(16)]
        self.math = []
        self.origins = {}
        self.exit = 1024 * (1 + len(self.program.ops))
        for source in range(32):
            self.origins[source] = source
        for step, op in enumerate(self.program.ops, 1):
            tick = 1024 * step
            role, i, j = self.owners[op.dest]
            if role != 'C':
                assert op.code == 'copy'
                owner = self.origins[op.srcs[0]]
                self.origins[op.dest] = owner
                self.fixed[owner].append((tick, op))
            elif op.code == 'mul':
                self.mul[i].append((op.dest, tick))
                self.math.append((tick, op))
                for src in op.srcs:
                    self.uses[self.origins[src]].append((src, tick))
            else:
                self.fixed[32+i].append((tick, op))
        self.baseline = tuple(self.seed_pattern(owner) for owner in range(48))

    def seed_pattern(self, owner):
        if owner < 32:
            routes = [(tick, src) for src, tick in self.uses[owner]]
            return make_pattern(self.fixed[owner], [(owner, 0)], self.uses[owner], routes)
        i = owner - 32
        out = self.program.outputs[i]
        return make_pattern(self.fixed[owner], self.mul[i], [(out, self.exit)], output=out)

    def input_patterns(self, owner, shift):
        slots = tuple(t for _, t in self.uses[owner])
        assert len(slots) == 4
        yield self.baseline[owner]
        uid = 1000 + 8 * owner

        def construct(captures, readers):
            cp = tuple((t, SSAOp('copy', uid + i, (src,)))
                       for i, (t, src) in enumerate(captures))
            return make_pattern(cp, [(owner, 0)], tuple(zip(readers, slots)),
                                tuple(zip(slots, readers)))

        yield construct((), (owner,) * 4)
        nearby = [t - 96 + owner for t in slots]
        if shift:
            # Leading and trailing sides of each nearby multiply/add cut.
            nearby += [max(owner+1, t - 1024 + 96 + owner) for t in slots]
        nearby = sorted(set(nearby))
        for tick in nearby:
            for mask in range(1, 16):
                if all(not (mask >> i & 1) or tick < t for i, t in enumerate(slots)):
                    yield construct(((tick, owner),),
                                    tuple(uid if mask >> i & 1 else owner for i in range(4)))
        for a, b in combinations(nearby, 2):
            middle = [i for i, t in enumerate(slots) if a < t < b]
            tail = [i for i, t in enumerate(slots) if b < t]
            if middle and tail:
                yield construct(((a, owner), (b, uid)),
                                tuple(uid + 1 if i in tail else uid if i in middle else owner
                                      for i in range(4)))
                yield construct(((a, owner), (b, owner)),
                                tuple(uid + 1 if i in tail else uid if i in middle else owner
                                      for i in range(4)))

    def output_patterns(self, owner, shift):
        yield self.baseline[owner]
        index = owner - 32
        uid = 1000 + owner * 8
        leaves = self.mul[index]
        for tree in ALL_15_TREES:
            delays = [(0, 0, 0)]
            if shift:
                delays += [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, 2, 0)]
            for waits in delays:
                times = [t for _, t in leaves]
                values = [v for v, _ in leaves]
                ops = []
                for i, (lhs, rhs) in enumerate(tree):
                    ready = max(times[lhs], times[rhs])
                    base_tick = ((ready // 1024) + waits[i]) * 1024
                    tick = min(self.exit - 1024, base_tick) + 128 + 3*index + i
                    assert ready < tick
                    times.append(tick)
                    values.append(uid+i)
                    ops.append((tick, SSAOp('add', uid+i, (values[lhs], values[rhs]))))
                yield make_pattern(tuple(ops), leaves, [(uid+2, self.exit)], output=uid+2)

    def materialize(self, patterns, tiers=None):
        ops = []
        source = {}
        for owner, pattern in enumerate(patterns):
            for tick, src in pattern.routes:
                source[tick, owner] = src
            ops.extend(pattern.ops)
        for tick, op in self.math:
            srcs = tuple(source[tick, self.origins[src]] for src in op.srcs)
            ops.append((tick, SSAOp('mul', op.dest, srcs)))
        ops.sort()
        assert len({t for t, _ in ops}) == len(ops)
        out = tuple(pattern.output for pattern in patterns[32:])
        prog = canonicalize_ssa(SSAProgram([op for _, op in ops], out))
        value_ids = [*range(32), *(op.dest for _, op in ops)]
        assert len(value_ids) == 32 + len(prog.ops)
        if tiers is None:
            return prog
        n, starts, ends, reads, _, _ = extract_liveness_and_cliques(prog)
        selected = [tiers[v] for v in value_ids]
        addrs = color_tiers_fast(n, starts, ends, reads, selected)
        return emit_ir_from_ssa(prog, addrs)


def optimize(trace, changes, target, seconds, shift, guide=False, prune=False, trials_limit=None):
    patterns = [tuple(dict.fromkeys(
                    (trace.input_patterns(owner, shift) if owner < 32
                     else trace.output_patterns(owner, shift))
                )) if owner in changes else (seed,)
                for owner, seed in enumerate(trace.baseline)]
    all_ticks = sorted({t for group in patterns for p in group
                        for _, a, b, _ in p.intervals for t in (a, b)})
    tick_id = {t: i for i,t in enumerate(all_ticks[:-1])}
    n_ticks = len(tick_id)
    tiers = 7
    dimensions = n_ticks * tiers
    cost, rows, cols, data = [], [], [], []
    equal = []
    slack = []
    def variable(weight):
        cost.append(weight)
        return len(cost)-1
    def coef(row, col, value):
        rows.append(row)
        cols.append(col)
        data.append(value)
    def equation():
        equal.append(0)
        return dimensions + len(equal)-1
    for i in range(tiers):
        for k in range(n_ticks):
            col = variable(0)
            slack.append(col)
            coef(i*n_ticks+k, col, 1)
            if k+1 < n_ticks:
                coef(i*n_ticks+k+1, col, -1)
    selectors, interval_variables = [], []
    for group in patterns:
        selector_row = equation()
        equal[-1] = 1
        z = [variable(0) for p in group]
        all_intervals = {}
        selectors.append(z)
        interval_variables.append(all_intervals)
        for p, selector in zip(group,z):
            coef(selector_row, selector, 1)
            for _, a, b, n in p.intervals:
                iv = (a, b, n)
                if iv not in all_intervals:
                    row = equation()
                    x = [variable(n*t) for t in range(1, tiers+1)]
                    all_intervals[iv] = row, x
                    for i, col in enumerate(x):
                        coef(row, col, 1)
                        coef(i*n_ticks + tick_id[a], col, 1)
                        if b in tick_id:
                            coef(i*n_ticks + tick_id[b], col, -1)
                coef(all_intervals[iv][0], selector, -1)
    caps = np.zeros(dimensions)
    caps[::n_ticks] = np.arange(1, 2*tiers, 2)
    bounds = np.concatenate((caps, equal))
    matrix = coo_matrix((data, (rows, cols)), shape=(len(bounds), len(cost))).tocsc()
    upper = np.ones(len(cost))
    upper[slack] = np.repeat(np.arange(1, 2*tiers, 2), n_ticks)
    integer = np.ones(len(cost))
    integer[slack] = 0
    objective = np.array(cost, dtype=float)
    relax = linprog(objective, A_eq=matrix, b_eq=bounds,
                    bounds=np.column_stack((np.zeros(len(cost)), upper)), method='highs')
    if not relax.success:
        raise RuntimeError(relax.message)
    if relax.fun > target + 1e-6:
        return 'LP', relax.fun, None
    if guide:
        rng = random.Random(228)
        deadline = time.monotonic() + seconds
        pool = [[(p,max(0,relax.x[col])) for p,col in zip(group,indices)
                 if relax.x[col] > 1e-6] for group,indices in zip(patterns,selectors)]
        largest = [max(group,key=lambda pair: pair[1])[0] for group in pool]
        branch = [i for i,group in enumerate(pool) if len(group) > 1]
        print('LP fractional groups', [(i,len(pool[i])) for i in branch], flush=True)
        seed = trace.baseline
        tested = set()
        trials = 0
        result = None
        while time.monotonic() < deadline and (trials_limit is None or trials < trials_limit):
            if not tested:
                choice = largest
            else:
                choice = [rng.choices([p for p,_ in group], [w for _,w in group])[0]
                          for group in pool]
                # Mix the LP solution and old schedule at capture/reduction owners.
                prob = rng.choice((0.0, .1, .25))
                choice = [seed[i] if rng.random() < prob else p for i,p in enumerate(choice)]
            key = tuple(choice)
            if key in tested:
                continue
            tested.add(key)
            trials += 1
            score, exact, ir = base.measure(trace.materialize(choice), .35, target+1)
            if ir and score <= target:
                target, result = score-1, ir
                print('round best', score, exact, trials, flush=True)
        print('round trials', trials, flush=True)
        return 'ROUND', relax.fun, result
    lower = np.zeros(len(cost))
    if prune:
        gap = target - relax.fun + 1e-5
        fix_at_lower = (relax.x < 1e-8) & (relax.lower.marginals > gap)
        fix_at_upper = (relax.x > upper-1e-8) & (-relax.upper.marginals > gap)
        fix_at_lower[slack] = False
        fix_at_upper[slack] = False
        lower[fix_at_upper] = upper[fix_at_upper]
        upper[fix_at_lower] = 0
        print('reduced-cost fixed', sum(fix_at_lower), sum(fix_at_upper), len(cost), flush=True)
    if np.max(abs(relax.x-np.rint(relax.x))) <= 1e-6:
        result = relax
    else:
        result = milp(objective, integrality=integer, bounds=Bounds(lower,upper),
                      constraints=(LinearConstraint(matrix,bounds,bounds),
                                   LinearConstraint(objective,-np.inf,target)),
                      options={'time_limit': seconds, 'mip_rel_gap': 0.0})
    if result.x is None:
        return f'MIP{result.status}', relax.fun, None
    chosen, tier = [], {}
    for group, indices, variants in zip(patterns,selectors,interval_variables):
        p, = [p for p,col in zip(group,indices) if result.x[col] > .5]
        chosen.append(p)
        for v, a, b, n in p.intervals:
            t, = [i for i,col in enumerate(variants[a,b,n][1],1) if result.x[col] > .5]
            tier[v] = t
    ir = trace.materialize(chosen, tier)
    assert verify_and_score_ir(ir) == round(result.fun)
    return f'MIP{result.status}', relax.fun, ir


def neighborhoods(trace):
    for slot, op in trace.math:
        lhs, rhs = (trace.origins[s] for s in op.srcs)
        _, out, _ = trace.owners[op.dest]
        # Vary both stages plus neighboring reductions tied to either staged input.
        adjacent = sorted(
            (abs(tick-slot), trace.owners[o.dest][1])
            for tick, o in trace.math if tick != slot and
            any(trace.origins[s] in (lhs,rhs) for s in o.srcs))
        yield frozenset((lhs, rhs, 32+out, 32+adjacent[0][1]))
    for _, op in trace.math:
        yield frozenset(trace.origins[s] for s in op.srcs)
    for out in range(32, 48):
        yield frozenset((out,))


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('path', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--seconds', type=float, default=90)
    cli.add_argument('--seed', type=int, default=228)
    cli.add_argument('--shift', action='store_true')
    cli.add_argument('--wide', action='store_true')
    cli.add_argument('--global-model', action='store_true')
    cli.add_argument('--guide', action='store_true')
    cli.add_argument('--prune', action='store_true')
    cli.add_argument('--round-trials', type=int)
    args = cli.parse_args()
    end = time.monotonic() + args.seconds
    text = args.path.read_text()
    best = verify_and_score_ir(text)
    args.output.write_text(text)
    rng = random.Random(args.seed)
    stats = defaultdict(int)
    while time.monotonic() < end:
        trace = Trace(text)
        if args.global_model:
            choices = [frozenset(range(48))]
        elif args.wide:
            choices = []
            for width in (3, 5, 8):
                for i in range(65-width):
                    owners = {trace.origins[v] for _, op in trace.math[i:i+width] for v in op.srcs}
                    owners.update(32+trace.owners[op.dest][1] for _, op in trace.math[i:i+width])
                    choices.append(frozenset(owners))
            choices = list(dict.fromkeys(choices))
        else:
            choices = list(dict.fromkeys(neighborhoods(trace)))
        rng.shuffle(choices)
        gained = False
        for owners in choices:
            if time.monotonic() >= end:
                break
            status, bound, witness = optimize(trace, owners, best-1,
                                              min(65, args.seconds-1) if args.global_model else .8,
                                              args.shift, args.guide, args.prune, args.round_trials)
            if args.global_model:
                print('global', status, bound, flush=True)
            stats[status] += 1
            if witness:
                score = verify_and_score_ir(witness)
                assert score < best
                best, text, gained = score, witness, True
                args.output.write_text(text)
                print('best', best, sorted(owners), status, bound, flush=True)
                break
        if not gained:
            break
    print('done', best, dict(stats), flush=True)


if __name__ == '__main__':
    main()
