"""Joint cut-by-cut forest beam with exact allocation of completed schedules."""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path
import random
import sys
import time

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[2]
sys.path.insert(0, str(next((ROOT / 'attempts').glob('attempt_0075*/work'))))
import exact_alloc as ea


@dataclass(frozen=True)
class State:
    forests: tuple
    order: tuple
    cost: float


class Panel:
    def __init__(self, raw, outputs):
        self.program, self.address = ea.parse_ir_to_ssa(raw)
        self.semantic = ea.decompile_semantics(self.program)
        self.outputs = outputs
        self.fixed = []
        self.ready = {}
        self.birth = {}
        self.original_slots = defaultdict(list)
        self.original_masks = defaultdict(set)
        self.ids = {}
        self.final = self.program.outputs
        self.skeleton_cuts = []
        for step, op in enumerate(self.program.ops, 1):
            meaning = self.semantic[op.dest]
            is_panel = meaning[0] == 'C' and meaning[1] in outputs
            if is_panel and op.code == 'add':
                _, c, mask = meaning
                self.original_slots[c].append(len(self.fixed))
                self.original_masks[c].add(mask)
                continue
            self.fixed.append(op)
            self.skeleton_cuts.append(step)
            if is_panel:
                _, c, mask = meaning
                j = outputs.index(c)
                self.ready[len(self.fixed)] = j, mask
                self.birth[j, mask] = len(self.fixed)
                self.ids[j, mask] = op.dest
        self.first = min(self.ready)
        self.last = max(max(x) for x in self.original_slots.values())
        self.last = min(len(self.fixed), self.last + 8)
        self.empty = tuple(() for _ in outputs)

    def search(self, rng, width, mode):
        _, birth, end, _, _, _ = ea.extract_liveness_and_cliques(self.program)
        stage_weights = {}
        for gap in range(self.first, self.last + 1):
            t = self.skeleton_cuts[gap - 1]
            total = sum(b <= t < e for b, e in zip(birth, end))
            stage_weights[gap] = (1 + mode * (max(0, total - 28) / 8)) * rng.uniform(.65, 1.35)
        timing = rng.choice((0.0, .16, .35, .8, 1.4))
        noise = rng.choice((.15, .6, 1.8))
        target = {}
        reward = {}
        for j, c in enumerate(self.outputs):
            target[j] = [g + rng.choice((-4, -2, -1, 0, 0, 1, 2, 4))
                         for g in self.original_slots[c]]
            reward[j] = {m: rng.uniform(-3, 3) for m in range(1, 16)}
        states = [State(self.empty, (), 0.0)]
        arrival = [0] * len(self.outputs)
        for gap in range(self.first, self.last + 1):
            incoming = self.ready.get(gap)
            if incoming:
                j, mask = incoming
                arrival[j] += 1
                states = [State(s.forests[:j] + (tuple(sorted((*s.forests[j], mask))),)
                                + s.forests[j + 1:], s.order, s.cost) for s in states]
            layers = [[] for _ in range(3 * len(self.outputs) + 1)]
            for s in states:
                layer = sum(arrival) - sum(len(f) for f in s.forests)
                layers[layer].append(s)
            carried = []
            for layer, group in enumerate(layers):
                if not group:
                    continue
                for s in prune(group, width):
                    live = sum(len(f) for f in s.forests if f != (15,))
                    carried.append(State(s.forests, s.order, s.cost + live * stage_weights[gap]))
                    for j, forest in enumerate(s.forests):
                        for a, b in combinations(forest, 2):
                            mask = a | b
                            merge_index = arrival[j] - len(forest)
                            cost = s.cost + timing * abs(gap - target[j][merge_index])
                            cost += reward[j][mask] + noise * rng.random()
                            updated = tuple(sorted((set(forest) - {a, b}) | {mask}))
                            forests = s.forests[:j] + (updated,) + s.forests[j + 1:]
                            layers[layer + 1].append(
                                State(forests, s.order + ((gap, j, a, b),), cost))
            states = prune(carried, width)
        return [s for s in states if all(f == (15,) for f in s.forests)]

    def build(self, state):
        ids = self.ids.copy()
        schedule = defaultdict(list)
        for index, (gap, j, a, b) in enumerate(state.order):
            m = a | b
            ids[j, m] = self.final[self.outputs[j]] if m == 15 else 200 + index
            schedule[gap].append(ea.SSAOp('add', ids[j, m], (ids[j, a], ids[j, b])))
        steps = []
        for gap, op in enumerate(self.fixed, 1):
            steps.append(op)
            steps.extend(schedule[gap])
        return ea.canonicalize_ssa(ea.SSAProgram(steps, self.final))

    def stats(self, state):
        born = Counter(self.birth.values())
        for gap, _, a, b in state.order:
            born[gap] -= 2 if a | b == 15 else 1
        live = area = peak = 0
        for g in range(1, len(self.fixed) + 1):
            live += born[g]
            peak = max(peak, live)
            area += live
        balanced = [self.outputs[j] for _, j, a, b in state.order
                    if a | b == 15 and a.bit_count() == b.bit_count() == 2]
        return peak, area, balanced


def prune(states, width):
    counts = Counter()
    output = []
    seen = set()
    for state in sorted(states, key=lambda s: s.cost):
        if state.order in seen or counts[state.forests] >= max(2, width // 5):
            continue
        seen.add(state.order)
        counts[state.forests] += 1
        output.append(state)
        if len(output) == width:
            break
    return output


def run(args):
    rng = random.Random(args.seed)
    raw = args.anchor.read_text()
    panels = [Panel(raw, tuple(map(int, p.split(',')))) for p in args.panels.split(';')]
    seen = set()
    scores = Counter()
    best = 676
    deadline = time.monotonic() + args.seconds
    iteration = 0
    while time.monotonic() < deadline:
        panel = panels[iteration % len(panels)]
        iteration += 1
        for state in panel.search(rng, args.width, rng.choice((0., 1., 3.))):
            if not any((a | b) not in panel.original_masks[panel.outputs[j]]
                       for _, j, a, b in state.order):
                continue
            if args.balanced and not panel.stats(state)[2]:
                continue
            prog = panel.build(state)
            key = tuple((o.code, o.srcs) for o in prog.ops)
            if key in seen:
                continue
            seen.add(key)
            place, cost, exact = ea.solve_tier_exact(prog, cutoff=best + 1, max_tier=8)
            scores[cost, bool(place), exact] += 1
            if place and cost < best:
                ir = ea.emit_ir_from_ssa(prog, place)
                assert ea.verify_and_score_ir(ir) == cost
                best = cost
                (WORK / (args.prefix + '_best.ir')).write_text(ir)
                print('best', best, 'optimal', exact, panel.outputs, panel.stats(state),
                      state.order, flush=True)
            if time.monotonic() >= deadline:
                break
        if iteration % 50 == 0:
            print('progress', iteration, len(seen), best, flush=True)
    print('done', iteration, len(seen), dict(scores), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--anchor', type=Path, default=WORK / 'control.ir')
    p.add_argument('--panels', default='6,10;5,6,10;6,9,10;6,10,14')
    p.add_argument('--seconds', type=float, default=12)
    p.add_argument('--width', type=int, default=30)
    p.add_argument('--seed', type=int, default=184)
    p.add_argument('--prefix', default='probe')
    p.add_argument('--balanced', action='store_true')
    run(p.parse_args())
