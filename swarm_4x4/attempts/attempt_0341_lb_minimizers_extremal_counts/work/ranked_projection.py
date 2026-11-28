"""Ablate the rank reserve on the 0323 archive, then allow new spill placements."""
from collections import Counter
from pathlib import Path
import importlib.util
import json
import sys

from ortools.sat.python import cp_model

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
PARENT = next((SWARM / "attempts").glob("attempt_0323_*")) / "work"
sys.dont_write_bytecode = True
spec = importlib.util.spec_from_file_location("residency", PARENT / "residency.py")
residency = importlib.util.module_from_spec(spec)
spec.loader.exec_module(residency)


def classify(record):
    # The parent replay checks original credit, masks, exact prices, and backwards
    # quadratic liveness. Live product counting below uses the same transition.
    inputs, exits, events = (record[k] for k in ("inputs", "exits", "events"))
    row, cost, masks, finals = residency.replay(events, inputs, exits)
    assert row == tuple(record["row"]) and cost == 448
    assert (masks, finals) == (record["masks"], record["output_masks"])
    memory = dict.fromkeys(inputs, False)
    producer = dict.fromkeys(inputs)
    observations = []
    reads = []
    for idx, (op, dst, sources, result, _) in enumerate(events):
        flags = [memory[a] for a in sources]
        for a, flag in zip(sources, flags):
            if a > 4 and flag:
                reads.append((idx, a, producer[a]))
        observations.append((op, dst, sources, flags, result))
        memory[dst], producer[dst] = result, idx
    live = set(exits)
    spills = set()
    for idx, (op, dst, sources, flags, result) in reversed(list(enumerate(observations))):
        if dst not in live:
            continue
        live.remove(dst)
        if result and op == "mul" and dst > 4:
            spills.add(idx)
        if result and op != "mul":
            live.update(a for a, flag in zip(sources, flags) if flag)
    assert len(reads) == row[5]
    return row, reads, spills


def solve(row, reads, spills, reserve, fixed):
    model = cp_model.CpModel()
    low = [model.new_bool_var(f"low_{i}") for i in range(row[5])]
    spill = model.new_int_var(0, row[5], "live_slow_products")
    model.add(spill <= sum(low))
    if fixed:
        model.add(spill == len(spills))
        for kind, (_, _, producer) in zip(low, reads, strict=True):
            if producer in spills:
                model.add(kind == 1)
    if reserve and row[9] == 12 and row[5] <= 2:
        model.add(sum(low) + 1 <= row[5])
    model.maximize(spill)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    status = solver.solve(model)
    if status == cp_model.INFEASIBLE:
        return None
    assert status == cp_model.OPTIMAL
    return dict(spills=solver.value(spill), low=solver.value(sum(low)))


def main():
    records = json.loads((PARENT / "traces448.json").read_text())["paths"]
    assert len(records) == len({tuple(r["row"]) for r in records}) == 21
    outcomes = []
    for r in records:
        row, reads, spills = classify(r)
        outcomes.append(dict(row=row, reads=reads, archived_spills=sorted(spills),
                             base=solve(row, reads, spills, False, True),
                             fixed=solve(row, reads, spills, True, True),
                             projected=solve(row, reads, spills, True, False)))
    for key in ("base", "fixed", "projected"):
        print(key, len([r for r in outcomes if r[key] is not None]),
              Counter(r["row"][5] for r in outcomes if r[key] is not None))
    (WORK / "ranked_projection.json").write_text(json.dumps(outcomes, indent=2) + "\n")


if __name__ == "__main__":
    main()
