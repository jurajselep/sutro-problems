"""Join deadline, matching and flattening quotas at one multiplication pivot."""
from itertools import permutations
from pathlib import Path
import json
import runpy

from z3 import And, Bool, If, Implies, Int, Not, Or, Solver, Sum, sat, unsat

work = Path(__file__).resolve().parent
attempts = work.parents[1]
prior = runpy.run_path(str(next(attempts.glob("attempt_0530_*/work/join_probe.py"))))
panel = json.loads(next(attempts.glob("attempt_0559_*/work/panel_tight.json")).read_text())

def count(bits):
    return Sum([If(b, 1, 0) for b in bits])

def a(i, k):
    return 4*i + k

def b(k, j):
    return 16 + 4*k + j

def partner_rank(unopened):
    return 4 * count(
        [Or(*[unopened[a(i,k)] for i in range(4)]) for k in range(4)] +
        [Or(*[unopened[b(k,j)] for j in range(4)]) for k in range(4)]
    )

opened = [Bool(f"opened_{u}") for u in range(32)]
new = [Bool(f"first_at_pivot_{u}") for u in range(32)]
through = [Or(x, y) for x, y in zip(opened, new)]
row = [Bool(f"row_{i}") for i in range(4)]
inner = [Bool(f"inner_{k}") for k in range(4)]
read16, front = Int("prefix16"), Int("front")
touch, double = Int("touch"), Int("double")
tail_touch, tail_double = Int("tail_touch"), Int("tail_double")
pivot_touch = Bool("pivot_touch")
slots = prior["p"] - front
common = [
    prior["r16"] == 20, prior["r25"] == 10,
    read16 >= 0, read16 <= 1, count(opened) <= 16 + read16,
    count(new) <= 1, front >= 3, slots >= 1,
    count(inner) >= 1, count(inner) <= 3, count(row) >= 1,
    Implies(pivot_touch, count(new) == 1),
    0 <= touch, touch <= slots, 0 <= double, double <= touch,
    0 <= tail_touch, tail_touch <= slots - 1,
    0 <= tail_double, tail_double <= tail_touch,
    tail_touch + If(pivot_touch, 1, 0) <= touch,
    tail_double <= double, double <= touch - If(pivot_touch, 1, 0),
]
for x,y in zip(opened,new):
    common.append(Not(And(x,y)))
for k in range(4):
    common.extend(Implies(And(inner[k],row[i]), opened[a(i,k)]) for i in range(4))
    common.extend(Implies(inner[k], through[b(k,j)]) for j in range(4))

for perm in permutations(range(4)):
    matching = [(a(i,k), b(k,perm[i])) for i in range(4) for k in range(4)]
    common.append(count([Not(And(opened[x],opened[y])) for x,y in matching]) <= touch)
    common.append(count([Not(And(through[x],through[y])) for x,y in matching]) <= tail_touch)

flattening = [partner_rank([Not(x) for x in opened]) <= touch + double,
              partner_rank([Not(x) for x in through]) <= tail_touch + tail_double]

records = []
for profile, old in zip(prior["profiles"], panel, strict=True):
    assert list(profile) == old["profile"]
    record = {"profile": profile}
    for name, extra in [("deadline_and_matching", []), ("joined", flattening),
                        ("joined_no_double", [*flattening, double == 0])]:
        witnesses = {}
        solver = Solver()
        solver.add(*prior["base"], *prior["profile_constraints"](profile), *common, *extra)
        for width in range(1, 5):
            for depth in range(1, 4):
                solver.push()
                solver.add(count(row) == width, count(inner) == depth)
                status = solver.check()
                assert status in (sat, unsat), status
                if status == sat:
                    model = solver.model()
                    witnesses[f"{width}/{depth}"] = {
                        "first_at_pivot": [u for u, bit in enumerate(new) if bool(model.eval(bit))],
                        "opened_before": [u for u, bit in enumerate(opened) if bool(model.eval(bit))],
                        **{str(x): model.eval(x).as_long() for x in
                           (front, slots, read16, touch, double, tail_touch, tail_double)},
                        "partner_before": model.eval(partner_rank([Not(x) for x in opened])).as_long(),
                        "partner_through": model.eval(partner_rank([Not(x) for x in through])).as_long(),
                    }
                solver.pop()
        record[name] = witnesses
    records.append(record)
    print(profile, {k: len(v) for k,v in record.items() if k != "profile"}, flush=True)
(work / "join_probe.json").write_text(json.dumps(records, indent=2) + "\n")
