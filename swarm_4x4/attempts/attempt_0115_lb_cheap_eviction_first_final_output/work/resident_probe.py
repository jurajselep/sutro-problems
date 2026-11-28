"""Unroll the four-slot residency automaton over a bounded instruction budget."""
from pathlib import Path
import argparse

from ortools.sat.python import cp_model


def probe(row, seconds):
    _, n0, n1, n4, m4, q4, t0, products, q1, e4, *_ = row
    model = cp_model.CpModel()
    counters = {key: [] for key in ("n0", "n1", "n4", "m4", "q4", "q1", "reads", "products", "final", "highfinal")}
    # 0 = quadratic-free (includes absent), 1 = quadratic, 2 = permanent final.
    cells = [model.new_constant(0) for _ in range(4)]
    # Each active instruction uses one or two reads. Multiplications alone use
    # at least 2*products reads, so this many time slots always suffices.
    active_flags = []
    for time in range(t0 - products):
        var = lambda lo, hi, name: model.new_int_var(lo, hi, f"{time}_{name}")
        # Operation types: padding, copy, signed addition, multiplication.
        kind = var(0, 3, "kind")
        active = model.new_bool_var(f"{time}_active")
        first, second, dst = (var(0, 6, name) for name in ("first", "second", "dst"))
        quadratic = var(0, 1, "quadratic")
        final = var(0, 1, "final")
        read1, read2 = var(0, 2, "type1"), var(0, 2, "type2")
        ess = var(0, 1, "essential")
        model.add_element(first, cells + [0, 1, 0], read1)
        model.add_element(second, cells + [0, 1, 0], read2)
        rules = [(0, 0, 0, 0, 0)]
        for left in range(3):
            rules.append((1, left, 0, int(left > 0), 0))
            for right in range(3):
                rules.append((2, left, right, 0, 0))
                if left or right:
                    rules.append((2, left, right, 1, 0))
                rules.append((3, left, right, 0, 0))
            if left == 0:
                rules.extend([(3, 0, 0, 1, 0), (3, 0, 0, 1, 1)])
        model.add_allowed_assignments([kind, read1, read2, quadratic, ess], rules)
        model.add(kind == 0).only_enforce_if(~active)
        model.add(kind > 0).only_enforce_if(active)
        model.add(first == 6).only_enforce_if(~active)
        model.add(first < 6).only_enforce_if(active)
        model.add_allowed_assignments([kind, second], [(k, s) for k in range(4)
            for s in ([6] if k < 2 else range(6))])
        model.add(dst == 6).only_enforce_if(~active)
        model.add(dst <= 4).only_enforce_if(active)
        model.add(final <= quadratic)
        model.add(final + ess <= 1)
        model.add_allowed_assignments([kind, final], [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)])
        new_kind = var(0, 2, "new_kind")
        model.add(new_kind == quadratic + final)
        next_cells = []
        for address, old in enumerate(cells):
            hit = model.new_bool_var(f"{time}_hit{address}")
            model.add(dst == address).only_enforce_if(hit)
            model.add(dst != address).only_enforce_if(~hit)
            new = var(0, 2, f"cell{address}")
            model.add(old < 2).only_enforce_if(hit)
            model.add(new == new_kind).only_enforce_if(hit)
            model.add(new == old).only_enforce_if(~hit)
            next_cells.append(new)
        cells = next_cells
        for source, typ in [(first, read1), (second, read2)]:
            keys = ["n0", "n1", "n4", "m4", "q4", "q1", "reads"]
            contributions = [var(0, 1, key) for key in keys]
            cases = []
            for k in range(4):
                for s in range(7):
                    for t in range(3):
                        linear = t == 0
                        nonmul = k in (1, 2)
                        r = int(s != 6)
                        cases.append((k, s, t, r * (linear and nonmul),
                                      r * (linear and nonmul and s > 0),
                                      int(linear and nonmul and s == 4),
                                      int(k == 3 and s == 4),
                                      int(s == 5), r * (not linear and s > 0), r))
            model.add_allowed_assignments([kind, source, typ, *contributions], cases)
            for key, v in zip(keys, contributions):
                counters[key].append(v)
        high = var(0, 1, "high_final")
        model.add_allowed_assignments([dst, final, high],
            [(d, f, int(d == 4 and f)) for d in [0, 1, 2, 3, 4, 6] for f in range(2)])
        for key, v in [("products", ess), ("final", final), ("highfinal", high)]:
            counters[key].append(v)
        if active_flags:
            model.add(active_flags[-1] >= active)
        active_flags.append(active)
    targets = dict(n0=n0, n1=n1, n4=n4, m4=m4, q4=q4, q1=q1, reads=t0, products=products,
                   final=16, highfinal=e4)
    for key, value in targets.items():
        model.add(sum(counters[key]) == value)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 4
    solver.parameters.max_time_in_seconds = seconds
    return solver.status_name(solver.solve(model))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--seconds", type=float, default=3)
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--stop", type=int, default=23)
    args = parser.parse_args()
    path = Path(__file__).with_name("rows443.txt")
    for index, line in enumerate(path.read_text().splitlines(), 1):
        if args.start <= index <= args.stop:
            row = tuple(map(int, line.split()))
            print(index, probe(row, args.seconds), flush=True)


if __name__ == "__main__":
    main()
