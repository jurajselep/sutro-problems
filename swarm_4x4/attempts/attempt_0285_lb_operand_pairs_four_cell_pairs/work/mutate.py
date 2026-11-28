"""Mutate only linear write destinations, keeping first-touch/read constraints."""
import argparse
import json
from pathlib import Path
from random import Random

from ortools.sat.python import cp_model

from retime import build
from reentry import ANCHORS, TIERS, charges, replay


def valid_stage(data, states):
    row, ops = data["row"], data["ops"]
    unused = {1 << (a - 1) for a in range(1, 33) if a not in data["clean"]}
    for state, (kind, dst, *src) in zip(states, ops, strict=False):
        if kind != "cancel" and not state[src[0]]:
            return False
        if kind == "add":
            u, v = (state[a] for a in src)
            if not u or not v or u == v:
                return False
            unused.difference_update([u, v])
    counts = [sum(a > t for kind, _, *src in ops if kind != "cancel" for a in src)
              for t in (0, 1, 4)]
    return not unused and all(n <= cap for n, cap in zip(counts, row[1:4], strict=True))


def generate(data, rng, count):
    seen = set()
    ops = data["ops"]
    indices = [i for i, op in enumerate(ops) if op[0] == "add" and i >= 7]
    for trial in range(3000):
        clone = [o.copy() for o in ops]
        for i in rng.sample(indices, min(len(indices), 1 + (trial % 6))):
            clone[i][1] = rng.randrange(2, 10)
        key = tuple(map(tuple, clone))
        if key in seen:
            continue
        seen.add(key)
        draft = {**data, "ops": clone}
        if valid_stage(draft, replay(clone)):
            yield draft
            count -= 1
            if not count:
                return


def solve(draft, limits, seconds):
    model, edges = build(draft, limits, None, free_labels=True, multiset=True)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 285
    status = solver.solve(model)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        chosen = sorted(pos for placements in edges.values() for var, pos in placements
                        for _ in range(solver.value(var)))
        return solver.status_name(status), chosen
    return solver.status_name(status), None


def main():
    p = argparse.ArgumentParser()
    p.add_argument("row", type=int)
    p.add_argument("--count", type=int, default=16)
    p.add_argument("--seconds", type=float, default=4)
    arg = p.parse_args()
    path = ANCHORS / f"anchor-{arg.row}.json"
    data = json.loads(path.read_text())
    rng = Random(285)
    for i, draft in enumerate(generate(data, rng, arg.count)):
        status, products = solve(draft, {}, arg.seconds)
        print(arg.row, i, status, flush=True)
        if products is not None:
            no_charge, chosen = solve(draft, {4: 0, 9: 0}, 3 * arg.seconds)
            counts = [len(charges(replay(draft["ops"]), products, t)) for t in TIERS]
            print(arg.row, i, "unrestricted episode totals", counts,
                  "zero budget", no_charge, flush=True)
            output = Path(__file__).with_name(f"mutated-{arg.row}-{i}.json")
            output.write_text(json.dumps({**draft, "products": products,
                                          "zero_products": chosen, "charges": counts}) + "\n")


if __name__ == "__main__":
    main()
