"""Compare LB-36 branches with and without the exact pivot-arrival condition."""
import json
from itertools import permutations
from pathlib import Path
import runpy
import sys

from z3 import And, Bool, If, Implies, Int, Not, Or, Solver, Sum, sat, unsat

sys.dont_write_bytecode = True
work = Path(__file__).resolve().parent
attempts = work.parents[1]
panel = runpy.run_path(str(next(attempts.glob("attempt_0559_*/work/probe.py"))))
prev = runpy.run_path(str(next(attempts.glob("attempt_0530_*/work/join_probe.py"))))
a, b = panel["a"], panel["b"]
prior = json.loads(next(attempts.glob("attempt_0540_*/work/cut_probe.json")).read_text())

def cardinality(bits):
    return Sum([If(bit, 1, 0) for bit in bits])

def contraction_units(inner):
    generators = [sum(1 << b(k, j) for k in inner) for j in range(4)]
    image = {sum(gen for j, gen in enumerate(generators) if selection >> j & 1)
             for selection in range(16)}
    return {v.bit_length() - 1 for v in image if v.bit_count() == 1}

for support in range(1, 16):
    inner = [k for k in range(4) if support >> k & 1]
    assert contraction_units(inner) == ({b(inner[0], j) for j in range(4)}
                                        if len(inner) == 1 else set())

opened = [Bool(f"arr_open_{x}") for x in range(32)]
new = [Bool(f"arr_new_{x}") for x in range(32)]
outer = [Bool(f"arr_row_{i}") for i in range(4)]
inner = [Bool(f"arr_inner_{k}") for k in range(4)]
prefix_reads, products = Int("arr_r16"), Int("arr_products")
common = [
    prefix_reads >= 0, prefix_reads + 19 <= prev["r16"], prefix_reads <= 1,
    cardinality(opened) <= 16 + prefix_reads, products >= 3,
]
common += [Not(And(x, y)) for x, y in zip(opened, new, strict=True)]
for k in range(4):
    common += [Implies(And(outer[i], inner[k]), opened[a(i, k)]) for i in range(4)]
    common += [Implies(inner[k], Or(opened[b(k, j)], new[b(k, j)])) for j in range(4)]
for perm in permutations(range(4)):
    quota = cardinality(Or(Not(opened[a(i, k)]), Not(opened[b(k, perm[i])]))
                        for i in range(4) for k in range(4))
    common.append(quota <= prev["p"] - products)

exact = [Not(new[a(i, k)]) for i in range(4) for k in range(4)]
exact += [Implies(new[b(k, j)], And(inner[k], cardinality(inner) == 1))
          for k in range(4) for j in range(4)]
transpose = [b(k, i) for i in range(4) for k in range(4)] + [
    a(j, k) for k in range(4) for j in range(4)]
results = []
for profile, saved in zip(prev["profiles"], prior["free"], strict=True):
    assert list(profile) == saved["profile"]
    quiet = set(saved["witness"]["unopened"])
    pins = [[], [opened[i] == (i not in quiet) for i in range(32)],
            [opened[i] == (transpose[i] not in quiet) for i in range(32)]]
    result = {"profile": profile, "scopes": {}}
    for label, pin in zip(("free", "pinned-A", "pinned-B"), pins, strict=True):
        cases = {}
        solver = Solver()
        solver.add(*prev["base"], *prev["profile_constraints"](profile), *common, *pin)
        for rows in range(1, 5):
            for width in range(1, 5):
                for count in (0, 1):
                    solver.push()
                    solver.add(cardinality(outer) == rows, cardinality(inner) == width,
                               cardinality(new) == count)
                    status = solver.check()
                    assert status in (sat, unsat)
                    if status == sat:
                        case = cases[f"{rows}/{width}/{count}"] = {}
                        for name, extra in (("baseline", []), ("exact", exact)):
                            solver.push()
                            solver.add(*extra)
                            checked = solver.check()
                            assert checked in (sat, unsat)
                            if checked == sat:
                                model = solver.model()
                                case[name] = {
                                    "opened": [i for i, x in enumerate(opened) if bool(model.eval(x))],
                                    "new": [i for i, x in enumerate(new) if bool(model.eval(x))],
                                    "rows": [i for i, x in enumerate(outer) if bool(model.eval(x))],
                                    "inner": [i for i, x in enumerate(inner) if bool(model.eval(x))],
                                }
                            solver.pop()
                    solver.pop()
        result["scopes"][label] = cases
        print(profile, label, "baseline", len(cases),
              "exact", sum("exact" in x for x in cases.values()), flush=True)
    results.append(result)
(work / "results.json").write_text(json.dumps(results, indent=2) + "\n")
