"""Exact small Chvátal–Gomory search on the projection and nine-cell budget."""
from itertools import combinations, product

import z3

from baseline import NAMES, enumerate_rows


VARIABLES = dict(zip(NAMES, z3.Ints(" ".join(NAMES))))
ROWS = {
    "touch0": ("c+n0", 32),
    "touch1": ("c+n1", 31),
    "touch4": ("c+n4", 28),
    "read0": ("t0-n0-2*p", 64),
    "cheap4": ("2*t0+2*m4+4*p-5*c", 536),
    "paired4": ("4*(n1+m4+q1)+6*p-5*c", 528),
    "arrival4": ("3*n4+m4+3*q4", 93),
    "exit4": ("e4", 12),
    "spill4": ("e4+q4", 13),
    "mix4": ("t0+m4", 196),
    "cutwidth9": ("r9", 34),
    "copy4": ("2*t0+2*n0+4*m4+4*p-3*c", 656),
    "copy9": ("2*t0+2*n0+4*r9+4*p+c", 756),
    "reserve0": ("t0-n0-3*p-d", 32),
    "reserve1": ("2*q1-p-2*d", 32),
    "dual4": ("4*(n0+m4)+16*p+8*d-10*c", 816),
    "paired9": ("4*(r9+n1+d)+8*p-c", 564),
    "cutwidth16": ("r16", 20),
    "spill25": ("r25", 8),
    "spill_copy9": ("2*t0+2*n0+4*r9+4*p+c", 760),
}
BRANCHES = [
    ("2*t0+2*m4+4*p-5*c >= 538", "2*n0+2*m4+8*p-5*c >= 408"),
    ("2*t0+2*r9+4*p-3*c >= 588", "2*t0+2*r9+2*p-3*c >= 522"),
    ("q4 >= 3", "3*n4+m4+2*q4 >= 96"),
]
OBJECTIVE = "t0+n1+p+q1+n4+m4+q4+e4+r9+r16+r25+31"


def parse(expr):
    return eval(expr, {"__builtins__": {}}, VARIABLES)


def coeffs(expr):
    return tuple(z3.simplify(z3.substitute(parse(expr), *[
        (x, z3.IntVal(int(name == var))) for name, x in VARIABLES.items()
    ])).as_long() for var in VARIABLES)


def ceil_div(x, denominator):
    return -(-x // denominator)


def search(targets):
    """Search supports of sizes 1–3, weights 1–3, divisors 2–8."""
    linear = {name: (coeffs(expr), rhs) for name, (expr, rhs) in ROWS.items()}
    found = {}
    for support in range(1, 4):
        for names in combinations(linear, support):
            if "spill_copy9" not in names or "copy9" in names:
                continue
            for weights in product(range(1, 4), repeat=support):
                summed = tuple(sum(weight * linear[name][0][i]
                                   for weight, name in zip(weights, names))
                               for i in range(len(VARIABLES)))
                rhs = sum(weight * linear[name][1] for weight, name in zip(weights, names))
                for divisor in range(2, 9):
                    if rhs % divisor == 0:
                        continue
                    aa = tuple(ceil_div(a, divisor) for a in summed)
                    bb = ceil_div(rhs, divisor)
                    excluded = frozenset(i for i, x in enumerate(targets)
                                         if sum(a*b for a, b in zip(aa, x)) < bb)
                    if excluded:
                        found.setdefault((aa, bb), (excluded, tuple(zip(names, weights)), divisor))
    return found


def verify_minimum(cuts):
    for cap in (438, 439):
        solver = z3.Solver()
        solver.add(*(x >= 0 for x in VARIABLES.values()))
        solver.add(*(parse(a) >= b for name, (a, b) in ROWS.items() if name != "spill_copy9"))
        solver.add(*(z3.Or(*map(parse, branch)) for branch in BRANCHES))
        solver.add(parse(OBJECTIVE) <= cap)
        for aa, bb in cuts:
            solver.add(sum(a*x for a, x in zip(aa, VARIABLES.values())) >= bb)
        result = solver.check()
        print("cap", cap, result)
        if result == z3.sat:
            print("witness", tuple(solver.model().eval(x).as_long() for x in VARIABLES.values()))
        assert result == (z3.unsat if cap == 438 else z3.sat)


def main():
    targets = sorted(enumerate_rows(438, True))
    found = search(targets)
    print("Distinct violated rounded cuts:", len(found))
    uncovered = set(range(len(targets)))
    selected = []
    while uncovered:
        cut, (excluded, terms, divisor) = min(
            found.items(), key=lambda item: (
                -len(item[1][0] & uncovered), len(item[1][1]),
                sum(weight for _, weight in item[1][1]),
                sum(abs(a) for a in item[0][0])))
        assert excluded & uncovered
        uncovered -= excluded
        selected.append(cut)
        print("certificate", terms, "divisor", divisor)
        print("rounded", f"{cut[1]} <=", dict((x, a) for x, a in zip(NAMES, cut[0]) if a))
        print("cuts rows", sorted(excluded), "uncovered", sorted(uncovered))
    verify_minimum(selected)


if __name__ == "__main__":
    main()
