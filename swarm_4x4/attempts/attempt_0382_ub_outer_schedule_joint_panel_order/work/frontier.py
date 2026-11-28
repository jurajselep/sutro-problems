"""Fixed-boundary ready-operation DP and exact Sutro replay."""
import argparse
from collections import Counter, defaultdict
import math
from pathlib import Path
import random
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next(SWARM.glob('attempts/attempt_0075*/work'))))
import exact_alloc as ea


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


class Window:
    def __init__(self, pg, left, right):
        self.pg, self.left, self.right = pg, left, right
        n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
        self.reads = reads
        self.full = (1 << (right - left)) - 1
        self.initial = sum(1 << v for v in range(n) if birth[v] <= left < end[v])
        self.outside = [sum(1 << v for v in range(n) if birth[v] <= g < end[v])
                        for g in (*range(left + 1), *range(right, len(pg.ops) + 1))]
        self.deps = []
        self.sources = []
        self.dest = []
        for op in pg.ops[left:right]:
            self.deps.append(sum(1 << (birth[v] - left - 1) for v in set(op.srcs)
                                 if birth[v] > left))
            self.sources.append(tuple(set(op.srcs)))
            self.dest.append(op.dest)
        self.uses = [0] * n
        for i, sources in enumerate(self.sources):
            for v in sources:
                self.uses[v] |= 1 << i
        self.exits = sum(1 << v for v in range(n) if end[v] > right and birth[v] <= right)

    def neighbors(self, done, live):
        todo = self.full ^ done
        for i in bits(todo):
            if self.deps[i] & todo:
                continue
            rest = todo ^ (1 << i)
            live2 = live | (1 << self.dest[i])
            for v in self.sources[i]:
                if not ((1 << v) & self.exits or self.uses[v] & rest):
                    live2 ^= 1 << v
            yield i, done | (1 << i), live2

    def reorder(self, path):
        ops = self.pg.ops
        return ea.canonicalize_ssa(ea.SSAProgram(
            ops[:self.left] + [ops[self.left+i] for i in path] + ops[self.right:],
            self.pg.outputs))


def frontier_dp(win, tiers, rng, beam, labels):
    tier_masks = [sum(1 << v for v, t in enumerate(tiers) if t == j) for j in range(1, 8)]
    # Slots overloaded at a cut and area occupied by weighted live intervals.
    # A lower vector at the same frontier stays lower after every continuation.
    weights = [rng.randint(1, 16) for _ in range(7)]
    newborn = [rng.randrange(4) for _ in win.dest]
    layer = {(0, win.initial): [((0, 0, 0, 0, 0), ())]}
    seen = 1
    clipped = 0

    def priority(label):
        p, path = label
        return (sum(p[:3]), p[3], p[4], path)

    for _ in win.dest:
        following = {}
        for (done, live), old_labels in layer.items():
            for i, done2, live2 in win.neighbors(done, live):
                key = done2, live2
                if key not in following:
                    occupancy = [(live2 & m).bit_count() for m in tier_masks]
                    overflow = [max(0, c - 2*j - 1) * weights[j]
                                for j, c in enumerate(occupancy)]
                    load = sum(c * w for c, w in zip(occupancy, weights))
                    following[key] = (overflow, load, [])
                overflow, load, kept = following[key]
                for p, path in old_labels:
                    q = (max(p[0], sum(overflow[:2])), max(p[1], sum(overflow[2:4])),
                         max(p[2], sum(overflow[4:])), p[3] + sum(overflow),
                         p[4] + load + newborn[i] * (live2.bit_count() % 5))
                    if any(all(a <= b for a, b in zip(old, q)) for old, _ in kept):
                        continue
                    kept[:] = [x for x in kept if not all(a <= b for a, b in zip(q, x[0]))]
                    kept.append((q, path + (i,)))
        seen += len(following)
        layer = {k: sorted(value[2], key=priority)[:labels] for k, value in following.items()}
        if len(layer) > beam:
            clipped += len(layer) - beam
            layer = dict(sorted(layer.items(), key=lambda pair: priority(pair[1][0]))[:beam])
    return next(iter(layer.values())), seen, clipped


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument('--anchor', type=Path, default=WORK/'control.ir')
    parser.add_argument('--output', type=Path, default=WORK/'best.ir')
    parser.add_argument('--windows', default='108:128,76:95,0:18')
    parser.add_argument('--rounds', type=int, default=2)
    parser.add_argument('--beam', type=int, default=600)
    parser.add_argument('--labels', type=int, default=8)
    parser.add_argument('--seed', type=int, default=382)
    args = parser.parse_args()
    rng = random.Random(args.seed)
    pg, addresses = ea.parse_ir_to_ssa(args.anchor.read_text())
    n, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    base = [ea.addr_cost(addresses[v]) for v in range(n)]
    best = (10**9, 10**9)
    scored = Counter()
    for window in args.windows.split(','):
        left, right = map(int, window.split(':'))
        win = Window(pg, left, right)
        relevant = list(set(bits(win.initial)) | set(win.dest))
        paths = {tuple(range(right-left))}
        for r in range(args.rounds):
            tiers = base.copy()
            if r:
                for v in rng.sample(relevant, rng.randint(1, min(12, len(relevant)))):
                    tiers[v] = min(7, max(1, tiers[v] + rng.choice([-1, 1])))
            orders, states, clipped = frontier_dp(win, tiers, rng, args.beam, args.labels)
            result = []
            for _, path in orders:
                if path in paths:
                    continue
                paths.add(path)
                reordered = win.reorder(path)
                allocation, score, exact = ea.solve_tier_exact(reordered, max_tier=7, time_limit=1)
                result.append((score, exact))
                scored[score, exact] += 1
                if allocation:
                    b, e = ea.extract_liveness_and_cliques(reordered)[1:3]
                    rank = score, sum(y-x for x,y in zip(b,e))
                    if rank < best:
                        best = rank
                        ir = ea.emit_ir_from_ssa(reordered, allocation)
                        assert ea.verify_and_score_ir(ir) == score
                        args.output.write_text(ir)
                        print('best', best, window, path, flush=True)
            print(window, r, states, clipped, result, flush=True)
            if best[0] < 665:
                break
        if best[0] < 665:
            break
    print('summary', best, sorted(scored.items()), flush=True)


if __name__ == '__main__':
    run()
