"""Join fixed SSA fragments by equal polynomials at an instruction boundary."""
import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import permutations, product
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0244*/work"))))
from shear import certified_floor, ea


@dataclass
class Cut:
    index: int
    products: frozenset
    available: dict
    live: dict


class Trace:
    def __init__(self, name, path):
        self.name = name
        ir = path.read_text()
        assert ea.verify_and_score_ir(ir) == 665, path
        self.program, _ = ea.parse_ir_to_ssa(ir)
        self.program = ea.canonicalize_ssa(self.program)
        _, _, end, _, _, _ = ea.extract_liveness_and_cliques(self.program)
        self.polynomials = {i: ((i,),) for i in range(32)}
        self.cuts = defaultdict(list)
        issued = set()
        available = {key: [i] for i, key in self.polynomials.items()}
        for index in range(len(self.program.ops) + 1):
            live = {
                key: tuple(v for v in values if end[v] > index)
                for key, values in available.items()
            }
            cut = Cut(index, frozenset(issued),
                      {key: tuple(values) for key, values in available.items()},
                      {key: values for key, values in live.items() if values})
            self.cuts[cut.products].append(cut)
            if index == len(self.program.ops):
                break
            op = self.program.ops[index]
            args = [self.polynomials[s] for s in op.srcs]
            if op.code == "copy":
                key = args[0]
            elif op.code == "mul":
                assert all(len(a) == len(a[0]) == 1 for a in args)
                key = (tuple(sorted(args[0][0] + args[1][0])),)
                assert key not in issued
                issued.add(key)
            else:
                assert op.code == "add"
                key = tuple(sorted(args[0] + args[1]))
            self.polynomials[op.dest] = key
            available.setdefault(key, []).append(op.dest)

    def cuts_by_products(self):
        yield from self.cuts.items()


def join(left, a, right, b, mode):
    if b.live.keys() - a.available.keys():
        return None
    mapping = {}
    for key, needs in b.live.items():
        offers = a.live.get(key, a.available[key])
        if mode == "oldest":
            offers = offers[::-1]
            needs = needs[::-1]
        for age, value in enumerate(reversed(needs)):
            mapping[value] = offers[-1 - min(age, len(offers) - 1)]
    ops = list(left.program.ops[:a.index])
    for op in right.program.ops[b.index:]:
        dest = 32 + len(ops)
        ops.append(ea.SSAOp(op.code, dest, tuple(mapping[s] for s in op.srcs)))
        mapping[op.dest] = dest
    outputs = tuple(mapping[s] for s in right.program.outputs)
    return ea.canonicalize_ssa(ea.SSAProgram(ops, outputs))


def fingerprint(p):
    ops = tuple((op.code, tuple(sorted(op.srcs))) for op in p.ops)
    return ops, p.outputs


def find_traces(names):
    traces = []
    seen = set()
    for name in names:
        path = WORK / "control.ir" if name == "control" else next(
            ATTEMPTS.glob(f"attempt_{name}_*/candidate/best_4x4.ir"))
        trace = Trace(name, path)
        key = fingerprint(trace.program)
        if key not in seen:
            seen.add(key)
            traces.append(trace)
    return traces, seen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seeds", nargs="*", default=["control", "0381", "0393", "0406", "0419"])
    parser.add_argument("--mode", choices=["newest", "oldest"], default="newest")
    parser.add_argument("--label", default="splice")
    args = parser.parse_args()
    traces, parents = find_traces(args.seeds)
    seen = set()
    stats = Counter()
    best = None
    for left, right in permutations(traces, 2):
        local = Counter()
        for signature, left_cuts in left.cuts_by_products():
            if not 0 < len(signature) < 64:
                continue
            for a, b in product(left_cuts, right.cuts.get(signature, ())):
                local["aligned"] += 1
                child = join(left, a, right, b, args.mode)
                if child is None:
                    local["missing polynomial"] += 1
                    continue
                key = fingerprint(child)
                if key in parents:
                    local["parent trace"] += 1
                    continue
                if key in seen:
                    local["duplicate"] += 1
                    continue
                seen.add(key)
                local["distinct"] += 1
                floor, scale = certified_floor(child)
                lower = (floor + scale - 1) // scale
                if lower >= 665:
                    local["664 excluded by integer prices"] += 1
                else:
                    local["below cutoff by LP"] += 1
                if best is not None and lower >= best:
                    continue
                loc, cost, exact = ea.solve_tier_exact(child, max_tier=8, time_limit=4)
                if loc is None:
                    local["allocator unresolved"] += 1
                    continue
                if exact and cost >= 665 and lower < 665:
                    local["664 excluded by 8-tier MILP only"] += 1
                if best is None or cost < best:
                    ir = ea.emit_ir_from_ssa(child, loc)
                    actual = ea.verify_and_score_ir(ir)
                    assert actual == cost, (actual, cost)
                    best = cost
                    (WORK / f"{args.label}.ir").write_text(ir)
                    print("witness", cost, lower, exact, left.name, a.index,
                          right.name, b.index, "products", len(signature), flush=True)
        stats.update(local)
        print(left.name, right.name, dict(local), flush=True)
    print("total", dict(stats), "best", best, flush=True)


if __name__ == "__main__":
    main()
