"""Join physical cut occupancy and suffix signatures on the same paid ports."""
import ast
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ATTEMPTS = HERE.parents[1]

def peer(number, path):
    return next(ATTEMPTS.glob(f"attempt_{number:04d}_*")) / path

# Import the parent function definitions without running its sweeps or writing
# files into the parent workspace.
source = peer(413, "work/probe.py")
tree = ast.parse(source.read_text())
stop = next(i for i, node in enumerate(tree.body)
            if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and
                 t.id == "results" for t in node.targets))
tree.body = tree.body[:stop]
parent = {"__file__": str(source)}
exec(compile(tree, str(source), "exec"), parent)
cp, rows = parent["cp"], parent["rows"]

original = parent["original_solver"]

def solve(row, exit_high, minimum_rank, equal_signature_pairs, gap_demands=0, restore_cap=0, prefix_products=True):
    captured = []
    class Capture:
        parameters = original().parameters
        def solve(self, model):
            captured.append(model)
            return cp.INFEASIBLE

    parent["original_solver"] = Capture
    try:
        parent["solve"](row, exit_high, True)
    finally:
        parent["original_solver"] = original
    model, = captured
    names = {v.name: model.get_int_var_from_proto_index(i)
             for i, v in enumerate(model.proto.variables)}
    paid = row[12]
    for start, tier, total in ((1, 4, sum(row[3:6]) + row[9]), (2, 9, row[10]),
                               (3, 16, row[11]), (4, 25, paid)):
        ports = sum(names[f"pre_{b}"] + names[f"pivot_{b}"] for b in range(start, 5))
        model.add(35 + ports <= tier + total)
    if prefix_products:
        # 0417 proves four multiplication nodes through the pivot. The
        # three strictly earlier nodes account for six multiplication ports.
        model.add(sum(names[f"mul_pre_{b}"] for b in range(5)) >= 6)
    # Under the tight-cut lemma these are distinct physical ports, including
    # exits. Equal signatures on disjoint pairs use one dimension per pair.
    model.add(names["pre_4"] == 0)
    model.add(names["input_4"] == names["untouched_4"])
    model.add(names["mul_4"] <= 10 - names["input_4"] - names["exit_4"])
    model.add(names["input_4"] + names["quad_resident_4"] + names["final_4"] <= paid)
    model.add(names["final_4"] + names["quad_resident_4"] == names["quad_4"] + names["exit_4"])
    model.add(minimum_rank + equal_signature_pairs + names["pre_4"] <= paid)
    model.add(2 * equal_signature_pairs <= names["quad_4"])
    # Sweep gap hypotheses explicitly. A restoration can discharge a gap
    # without reading a high exact source at the demand instruction.
    slow = model.new_int_var(0, paid, "slow_debits_4")
    restored = model.new_int_var(0, restore_cap, "restored_gap_demands_4")
    model.add(slow <= names["mul_4"])
    model.add(gap_demands <= slow + restored)
    solver = original()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 430
    status = solver.solve(model)
    assert status in (cp.OPTIMAL, cp.INFEASIBLE)
    if status == cp.OPTIMAL:
        return {name: solver.value(var) for name, var in names.items()}

def main():
    results = []
    for exits in (0, 1, 2):
        for rank, pairs in ((0, 0), (9, 0), (10, 0), (9, 1), (10, 1), (11, 0)):
            cases = [(row, solve(row, exits, rank, pairs)) for row in rows]
            kept = [(row, witness) for row, witness in cases if witness is not None]
            print(f"high exits={exits} residual rank>={rank} "
                  f"disjoint equal quadratic pairs>={pairs}: {len(kept)}/{len(rows)}",
                  flush=True)
            results.append(dict(exits=exits, rank=rank, pairs=pairs, kept=kept))
    for exits in (0, 1, 2):
        counts = [sum(solve(row, exits, 10, 0, prefix_products=enabled) is not None
                      for row in rows) for enabled in (False, True)]
        print(f"high exits={exits}, add 0417 prefix product count: {counts}", flush=True)
    for exits in (0, 1, 2):
        for gaps in (0, 1, 2, 3, 4):
            kept = [sum(solve(row, exits, 10, 0, gaps, limit) is not None for row in rows)
                    for limit in (0, 1)]
            print(f"high exits={exits}, gaps>={gaps}, restoration caps (0, 1): {kept}", flush=True)
    (HERE / "cut_conjunction.json").write_text(json.dumps(results, indent=2) + "\n")

if __name__ == "__main__":
    main()
