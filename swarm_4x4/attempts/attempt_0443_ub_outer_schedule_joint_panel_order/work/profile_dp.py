"""Enumerate ready operations with fixed storage-tier profiles."""
import argparse
from collections import Counter
from pathlib import Path
import random
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next(SWARM.glob("attempts/attempt_0075*/work"))))
import exact_alloc as ea


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


class Window:
    def __init__(self, pg, left, right):
        self.pg, self.left, self.right = pg, left, right
        n, birth, end, self.reads, _, _ = ea.extract_liveness_and_cliques(pg)
        self.full = (1 << (right - left)) - 1
        self.entry = sum(1 << v for v in range(n) if birth[v] <= left < end[v])
        self.exit = sum(1 << v for v in range(n) if birth[v] <= right < end[v])
        self.exterior = [sum(1 << v for v in range(n) if birth[v] <= g < end[v])
                         for g in (*range(left + 1), *range(right, len(pg.ops) + 1))]
        self.ops = pg.ops[left:right]
        self.deps = [sum(1 << (birth[v] - left - 1) for v in set(op.srcs)
                         if birth[v] > left) for op in self.ops]
        self.uses = [0] * n
        for i, op in enumerate(self.ops):
            for v in op.srcs:
                self.uses[v] |= 1 << i

    def graph(self, max_states, precedence=()):
        dependencies = self.deps.copy()
        for before, after in precedence:
            dependencies[after-self.left] |= 1 << (before-self.left)
        layers = [{0: self.entry}]
        edges = {}
        for _ in self.ops:
            following = {}
            for done, live in layers[-1].items():
                todo = self.full ^ done
                transitions = []
                for i in bits(todo):
                    if dependencies[i] & todo:
                        continue
                    op = self.ops[i]
                    rest = todo ^ (1 << i)
                    keep = live | (1 << op.dest)
                    for v in op.srcs:
                        if not ((1 << v) & self.exit or self.uses[v] & rest):
                            keep &= ~(1 << v)
                    target = self.full ^ rest
                    following[target] = keep
                    transitions.append((i, target))
                edges[done] = transitions
                if len(edges) + len(following) > max_states:
                    return None
            layers.append(following)
        if not layers[-1]:
            raise ValueError("Precedence constraints admit no order")
        assert layers[-1] == {self.full: self.exit}
        return layers, edges

    def reorder(self, path):
        return ea.canonicalize_ssa(ea.SSAProgram(
            self.pg.ops[:self.left] + [self.ops[i] for i in path] + self.pg.ops[self.right:],
            self.pg.outputs))


def profile_path(graph, tiers, weights, soft=False):
    """One undominated (total overflow, weighted live area) per live frontier."""
    layers, edges = graph
    masks = [0] * (max(tiers) + 1)
    for v,t in enumerate(tiers):
        masks[t] |= 1 << v
    previous = {0: (0, 0, ())}
    for layer in layers[1:]:
        following = {}
        for state, label in previous.items():
            for i, target in edges[state]:
                if target not in following:
                    live = layer[target]
                    overflow = sum(max(0, (live & m).bit_count() - (2*t-1))
                                   for t, m in enumerate(masks) if t)
                    if not soft and overflow:
                        following[target] = None
                        continue
                    area = sum(weights[v] for v in bits(live))
                    following[target] = (overflow, area, None)
                if following[target] is None:
                    continue
                overflow, area, best = following[target]
                proposal = (label[0] + overflow, label[1] + area, label[2] + (i,))
                if best is None or proposal < best:
                    following[target] = (overflow, area, proposal)
        previous = {key: info[2] for key, info in following.items() if info is not None}
        if not previous:
            return None
    return next(iter(previous.values()))


def replay(win, path):
    reordered = win.reorder(path)
    allocation, score, exact = ea.solve_tier_exact(reordered, max_tier=7, time_limit=1)
    if not allocation:
        return score, exact, None, None
    birth, end = ea.extract_liveness_and_cliques(reordered)[1:3]
    ir = ea.emit_ir_from_ssa(reordered, allocation)
    assert ea.verify_and_score_ir(ir) == score
    return score, exact, sum(e-b for b,e in zip(birth,end)), ir


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--anchor", type=Path, default=WORK / "control.ir")
    parser.add_argument("--output", type=Path, default=WORK / "best.ir")
    parser.add_argument("--windows", default="116:135,122:137,79:94")
    parser.add_argument("--rounds", type=int, default=1)
    args = parser.parse_args()
    pg, address = ea.parse_ir_to_ssa(args.anchor.read_text())
    tiers = [ea.addr_cost(address[v]) for v in range(len(address))]
    rng = random.Random(443)
    best = (10**9, 10**9)
    results = Counter()
    for left, right in (map(int, item.split(":")) for item in args.windows.split(",")):
        win = Window(pg,left,right)
        graph = win.graph(30000)
        if graph is None:
            print(left,right,"graph capped",flush=True)
            continue
        paths = {tuple(range(right-left))}
        for run in range(args.rounds):
            weight = [1] * len(tiers) if run == 0 else [rng.randrange(1,20) for _ in tiers]
            _, _, path = profile_path(graph, tiers, weight)
            if path in paths:
                continue
            paths.add(path)
            score, exact, span, ir = replay(win, path)
            results[score, exact] += 1
            print(left,right,len(graph[1]),score,exact,span,flush=True)
            if ir and (score,span) < best:
                best = score,span
                args.output.write_text(ir)
                print("best",best,path,flush=True)
    print("summary",best,sorted(results.items()),flush=True)


if __name__ == "__main__":
    main()
