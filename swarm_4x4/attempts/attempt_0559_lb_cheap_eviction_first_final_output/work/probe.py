"""Measure the opposite-panel deadline and test the LB-36 projection."""
from itertools import permutations
import json
from pathlib import Path
import runpy
import sys

from z3 import And, Bool, If, Implies, Int, Not, Or, Solver, Sum, sat, unsat

sys.dont_write_bytecode = True
work = Path(__file__).resolve().parent
attempts = work.parents[1]
source = next(attempts.glob("attempt_0526_*/work/probe.py"))
peer = runpy.run_path(str(source))
addresses, multiply, insert, nullspace, score = (
    peer[k] for k in ("addresses", "odd_monomials", "insert", "nullspace", "score")
)

def a(i, k):
    return 4*i + k

def b(k, j):
    return 16 + 4*k + j

def mask(indices):
    return sum(1 << i for i in indices)

def deadline(direction):
    need = direction
    for k in range(4):
        aa = mask(a(i, k) for i in range(4))
        bb = mask(b(k, j) for j in range(4))
        if direction & aa:
            need |= bb
        if direction & bb:
            need |= aa
    return need

def replay(path):
    start, *ops, out = path.read_text().splitlines()
    state = {address: {(i,)} for i, address in enumerate(addresses(start))}
    seen = 0
    events = []
    for line in ops:
        kind = line.split()[0]
        dst, *src = addresses(line)
        vals = [state[address] for address in src]
        linear = [mask(m[0] for m in poly if len(m) == 1) for poly in vals]
        before = seen
        for poly in vals:
            for monom in poly:
                if len(monom) == 1:
                    seen |= 1 << monom[0]
        events.append((kind, vals, linear, before, seen))
        state[dst] = vals[0] if kind == "copy" else (
            multiply(*vals) if kind == "mul" else vals[0] ^ vals[1])
    pure = {}
    for index in reversed(range(len(events))):
        kind, vals, linear, before, after = events[index]
        later = pure.copy()
        for poly, v in zip(vals, linear, strict=True):
            if all(len(m) == 1 or m[0] == m[1] for m in poly):
                insert(pure, v)
        if len(pure) == 32:
            break
    directions = nullspace(later)
    assert directions and kind == "mul"
    result = []
    for direction in directions:
        required = deadline(direction)
        # Independent derivative expansion on the actual sixteen outputs.
        contracted = 0
        for address in addresses(out):
            value = 0
            for term in state[address]:
                if len(term) == 2 and term[0] != term[1]:
                    x, y = term
                    if direction >> x & 1:
                        value ^= 1 << y
                    if direction >> y & 1:
                        value ^= 1 << x
            contracted |= value
        assert required == direction | contracted
        assert required & ~after == 0
        assert direction & ~before == 0
        assert (after & ~before).bit_count() <= 1
        result.append(dict(direction=hex(direction), own=direction.bit_count(),
                           opposite=contracted.bit_count(), need=required.bit_count(),
                           newly_met=(required & ~before).bit_count()))
    return dict(file=path.name, cost=score(path.read_text()), pivot=index+1,
                opened_before=before.bit_count(), opened_through=after.bit_count(),
                directions=result)

def screen(tight):
    peer_path = next(attempts.glob("attempt_0530_*/work/join_probe.py"))
    prev = runpy.run_path(str(peer_path))
    profiles = prev["profiles"]
    read16 = Int("panel_prefix_above16")
    before_products = Int("panel_prefix_products")
    opened = [Bool(f"panel_open_{i}") for i in range(32)]
    pivot = [Bool(f"panel_new_{i}") for i in range(32)]
    col = [Bool(f"panel_A_inner_{k}") for k in range(4)]
    row = [Bool(f"panel_A_outer_{i}") for i in range(4)]
    # Transposition with exchange of A and B preserves the matching quotas.
    # Hence the one-sided rank-one separator can be placed on A.
    def count(bits):
        return Sum([If(v, 1, 0) for v in bits])

    product_count = prev["p"]
    shared = [read16 >= 0, read16 <= 1, read16 + 19 <= prev["r16"],
              prev["r25"] == 10, count(opened) <= 16 + read16,
              count(pivot) <= (1 if tight else 2), before_products >= 3, count(col) >= 1, count(row) >= 1]
    shared += [Not(And(x, y)) for x, y in zip(opened, pivot, strict=True)]
    through = [Or(x, y) for x, y in zip(opened, pivot, strict=True)]
    for k in range(4):
        shared += [Implies(And(col[k], row[i]), (opened if tight else through)[a(i, k)]) for i in range(4)]
        shared += [Implies(col[k], through[b(k, j)]) for j in range(4)]
    for perm in permutations(range(4)):
        quota = count(Or(Not(opened[a(i, k)]), Not(opened[b(k, perm[i])]))
                      for i in range(4) for k in range(4))
        shared.append(quota <= product_count - before_products)

    prior = json.loads(next(attempts.glob("attempt_0540_*/work/cut_probe.json")).read_text())
    result = []
    for profile, record in zip(profiles, prior["free"], strict=True):
        assert profile == tuple(record["profile"]) or list(profile) == record["profile"]
        quiet = set(record["witness"]["unopened"])
        transpose = [b(k, i) for i in range(4) for k in range(4)] + [
            a(j, k) for k in range(4) for j in range(4)]
        pins = [[opened[i] == (i not in quiet) for i in range(32)],
                [opened[i] == (transpose[i] not in quiet) for i in range(32)]]
        cases = {}
        for pinned in range(3):
            for outer in range(1, 5):
                for inner in range(1, 5):
                    solver = Solver()
                    solver.add(*prev["base"], *prev["profile_constraints"](profile), *shared,
                               count(col) == inner, count(row) == outer)
                    if pinned:
                        solver.add(*pins[pinned-1])
                    status = solver.check()
                    assert status in (sat, unsat), status
                    if status == sat:
                        m = solver.model()
                        cases[f"{pinned}/{outer}/{inner}"] = {
                            "opened": [i for i, x in enumerate(opened) if bool(m.eval(x))],
                            "new_at_pivot": [i for i, x in enumerate(pivot) if bool(m.eval(x))],
                            "outer_support": [i for i, x in enumerate(row) if bool(m.eval(x))],
                            "inner_support": [i for i, x in enumerate(col) if bool(m.eval(x))],
                            "prefix_reads_above16": m.eval(read16).as_long(),
                            "prefix_products": m.eval(before_products).as_long(),
                        }
        # Pinned witnesses can have either orientation. The free census can use A by symmetry.
        result.append(dict(profile=profile, cases=cases))
        print(profile, "tight", tight, "free", sorted(k[2:] for k in cases if k.startswith("0/")),
              "pinned A/B", [sum(k.startswith(f"{j}/") for k in cases) for j in (1, 2)],
              flush=True)
    return result

if __name__ == "__main__":
    controls = [work.parent / "candidate/best_4x4.ir",
                next(attempts.glob("attempt_0526_*/work/square_control.ir")),
                next(attempts.glob("attempt_0527_*/work/reordered_positive.ir")),
                next(attempts.glob("attempt_0526_*/work/dense_baseline.ir")),
                next(attempts.glob("attempt_0526_*/work/dense_square.ir"))]
    observations = [replay(path) for path in controls]
    for x in observations:
        print(x, flush=True)
    (work / "controls.json").write_text(json.dumps(observations, indent=2) + "\n")
    for tight in (False, True):
        label = "tight" if tight else "relaxed"
        (work / f"panel_{label}.json").write_text(json.dumps(screen(tight), indent=2) + "\n")
