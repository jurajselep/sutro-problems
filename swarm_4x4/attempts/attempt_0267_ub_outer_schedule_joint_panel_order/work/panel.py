"""Joint tree and cut mutations, ranked by the live panel frontier."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import random
import sys
import time

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next(SWARM.glob("attempts/attempt_0075*/work"))))
import exact_alloc as ea


class Panel:
    def __init__(self, raw, outputs):
        self.outputs = outputs
        pg, addr = ea.parse_ir_to_ssa(raw)
        sem = ea.decompile_semantics(pg)
        self.finals = pg.outputs
        self.fixed = []
        self.arrival = {}
        self.ids = {}
        trees = defaultdict(list)
        slots = defaultdict(list)
        self.baseline_order = []
        for op in pg.ops:
            tag, index, mask = sem[op.dest]
            if tag == "C" and index in outputs and op.code == "add":
                a, b = sorted(sem[v][2] for v in op.srcs)
                self.baseline_order.append((len(self.fixed), index, mask))
                trees[index].append((a,b))
                slots[index].append(len(self.fixed))
            else:
                self.fixed.append(op)
                if tag == "C" and index in outputs:
                    self.arrival[index, mask] = len(self.fixed)
                    self.ids[index, mask] = op.dest
        self.trees = {}
        self.base = {}
        self.minimum = {}
        for c in outputs:
            opts = set()
            for t in ea.ALL_15_TREES:
                masks = [1,2,4,8]
                pairs = []
                for a, b in t:
                    pairs.append(tuple(sorted((masks[a],masks[b]))))
                    masks.append(masks[a] | masks[b])
                opts.add(tuple(pairs))
                if masks[4].bit_count() == masks[5].bit_count() == 2:
                    opts.add((pairs[1],pairs[0],pairs[2]))
            self.trees[c] = sorted(opts)
            tree = tuple(trees[c])
            self.base[c] = tree, tuple(slots[c])
            for t in opts:
                birth = {m: self.arrival[c,m] for m in (1,2,4,8)}
                floor = []
                for a,b in t:
                    birth[a | b] = max(birth[a],birth[b])
                    floor.append(birth[a | b])
                self.minimum[c,t] = tuple(floor)

        n, born, end, _, _, _ = ea.extract_liveness_and_cliques(pg)
        original_cuts = [0] + [i for i, op in enumerate(pg.ops, 1)
                               if not (op.code == "add" and sem[op.dest][1] in outputs)]
        self.blockers = []
        for cut in original_cuts:
            live = Counter(ea.addr_cost(addr[v]) for v in range(n)
                           if born[v] <= cut < end[v]
                           and not (sem[v][0] == "C" and sem[v][1] in outputs))
            self.blockers.append((sum(live.values()), live[1], live[2]))
        self.baseline_area = self.pressure(self.base, 0, 0)[0]

    def pressure(self, state, cold, exit_weight):
        # Optimize the area of live unfinished sums, emphasizing cuts with
        # many fixed occupants. Final values carry a separate lifetime cost.
        live = [0] * (len(self.fixed) + 1)
        for c, (_, slots) in state.items():
            for m in (1,2,4,8):
                live[self.arrival[c,m]] += 1
            for step in slots:
                live[step] -= 1
            live[slots[-1]] -= 1
        active = area = penalty = peak = 0
        for delta, (fixed, first, second) in zip(live, self.blockers):
            active += delta
            area += active
            peak = max(peak, active)
            penalty += active * (max(0, fixed - 24) + first + second)
        exit_span = sum(len(self.fixed) - slots[-1] for _, slots in state.values())
        return area, area + cold * penalty + exit_weight * exit_span, peak

    def build(self, state, rng, order_mode):
        ids = self.ids.copy()
        at = defaultdict(list)
        control_order = {(c, m): i for i, (_, c, m) in enumerate(self.baseline_order)}
        for c,(tree,slots) in state.items():
            for j, ((a,b), g) in enumerate(zip(tree,slots)):
                m = a | b
                ids[c,m] = self.finals[c] if m == 15 else 1000 + 4*c + j
                at[g].append((c,j,a,b,m))
        ops = []
        for g, op in enumerate(self.fixed, 1):
            ops.append(op)
            pending = at[g]
            while pending:
                eligible = [entry for entry in pending
                            if all(not (other[0] == entry[0] and other[4] in entry[2:4])
                                   for other in pending)]
                if order_mode == 0:
                    chosen = min(eligible, key=lambda x: control_order.get((x[0],x[4]), 100+x[0]))
                elif order_mode == 1:
                    chosen = min(eligible, key=lambda x: (x[4] != 15, x[0], x[1]))
                else:
                    chosen = rng.choice(eligible)
                pending.remove(chosen)
                c, _, a, b, m = chosen
                ops.append(ea.SSAOp("add", ids[c,m], (ids[c,a],ids[c,b])))
        return ea.canonicalize_ssa(ea.SSAProgram(ops, self.finals))

    def mutate(self, state, rng, scale, tree_prob):
        state = state.copy()
        for c in rng.sample(self.outputs, rng.choice((1,1,2,2,len(self.outputs)))):
            tree, times = state[c]
            if rng.random() < tree_prob:
                tree = rng.choice(self.trees[c])
            lower = self.minimum[c,tree]
            desired = list(times)
            for j in rng.sample(range(3), rng.choice((1,1,2,3))):
                desired[j] += rng.randint(-scale, scale)
                if rng.random() < .20:
                    desired[j] = lower[j] + rng.randrange(4)
            slots = []
            for j, g in enumerate(desired):
                if j:
                    # The two branches of a balanced tree are independent,
                    # but retain their specified order for equal-cut replay.
                    g = max(g, slots[-1])
                slots.append(min(len(self.fixed), max(lower[j], g)))
            state[c] = tree, tuple(slots)
        return state


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--anchor", type=Path, default=WORK/"control.ir")
    parser.add_argument("--seconds", type=float, default=15)
    parser.add_argument("--panels", default="0,4,8,12;1,5,9;2,6,10;0,8,12;6,10,14")
    parser.add_argument("--label", default="pilot")
    parser.add_argument("--seed", type=int, default=267)
    parser.add_argument("--batch", type=int, default=24)
    parser.add_argument("--crossover", action="store_true")
    args = parser.parse_args()
    rng = random.Random(args.seed)
    raw = args.anchor.read_text()
    panels = [Panel(raw, tuple(map(int, p.split(",")))) for p in args.panels.split(";")]
    populations = [[(ea.verify_and_score_ir(raw), p.baseline_area, p.base)] for p in panels]
    counts = Counter()
    seen = set()
    best = 700
    best_delta = 100_000
    end = time.monotonic() + args.seconds
    i = 0
    while time.monotonic() < end:
        index = i % len(panels)
        p, pool = panels[index], populations[index]
        i += 1
        cold = rng.choice((0,.08,.20))
        exit_weight = rng.choice((0,.35,.8,1.15))
        proposals = []
        for _ in range(args.batch):
            parent = rng.choice(pool)[2]
            if args.crossover and len(pool) > 2:
                donor = rng.choice(pool)[2]
                parent = {c:rng.choice((parent[c],donor[c])) for c in p.outputs}
            state = p.mutate(parent, rng, rng.choice((1,2,4,7)), rng.choice((.2,.6,1.)))
            if all(state[c][0] == p.base[c][0] for c in p.outputs):
                continue
            area, rank, peak = p.pressure(state, cold, exit_weight)
            proposals.append((rank + rng.uniform(0,4), area, peak, state))
        for _, area, peak, state in sorted(proposals, key=lambda x: x[0])[:4]:
            pg = p.build(state, rng, rng.randrange(3))
            key = tuple(pg.ops)
            if key in seen:
                continue
            seen.add(key)
            place, cost, exact = ea.solve_tier_exact(pg, cutoff=min(best + 3, 678), max_tier=8)
            counts[(index, cost, bool(place), exact)] += 1
            if place:
                pool.append((cost, area, state))
                pool.sort(key=lambda x: (x[0], x[1]))
                del pool[24:]
                delta = area - p.baseline_area
                if cost < best or (args.crossover and cost == best and delta < best_delta):
                    ir = ea.emit_ir_from_ssa(pg, place)
                    assert ea.verify_and_score_ir(ir) == cost
                    best = cost
                    best_delta = delta
                    (WORK / (args.label + "_best.ir")).write_text(ir)
                    print("best", i, cost, exact, p.outputs, "area", p.baseline_area, area,
                          "peak", peak, "state", state, flush=True)
            if time.monotonic() >= end:
                break
    print("done", i, len(seen), sorted(counts.items()), flush=True)


if __name__ == "__main__":
    main()
