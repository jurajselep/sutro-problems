"""Optimize slow product ports on fixed linear-stage and product orders."""
from collections import defaultdict
import json
from pathlib import Path

from ortools.sat.python import cp_model


def timeline(data):
    """Record mandatory directions, optional product ports, and possible arrivals."""
    products = defaultdict(list)
    for stage, a, b in data["products"]:
        products[stage].append((a, b))
    memory = {a: 1 << (a - 1) for a in range(1, 33)}
    rows = [(0, frozenset(memory[a] for a in range(1, 5)), (), None)]
    for stage, (op, dst, *src) in enumerate(data["ops"] + [("end", 0)]):
        for a, b in products[stage]:
            rows.append((stage, frozenset(), (memory[a], memory[b]), None))
        if op == "end":
            break
        if op == "cancel":
            assert "cancel_masks" in data or len(src) == 1
            masks = data.get("cancel_masks")
            value = masks[src[0]] if masks is not None else 1 << (32 + src[0])
            required = frozenset()
        else:
            required = frozenset(memory[a] for a in src if a <= 4)
            value = memory[src[0]]
            if op == "add":
                value ^= memory[src[1]]
        rows.append((stage, required, (), None))
        memory[dst] = value
        rows.append((stage + 1, frozenset(), (), value if dst <= 4 else None))
    return rows


def solve(rows, reserve_stage=None, return_cap=0):
    """Choose cheap intervals with starts at legal arrivals and charge their repeats."""
    model = cp_model.CpModel()
    directions = set().union(*(set(need) | set(ports) for _, need, ports, _ in rows))
    initial = rows[0][1]
    previous = {v: int(v in initial) for v in directions}
    births = defaultdict(list)
    objective = []
    for t, (stage, required, ports, arrival) in enumerate(rows[1:], 1):
        present = {v: model.new_bool_var(f"present_{t}_{v}") for v in directions}
        model.add(sum(present.values()) <= (3 if reserve_stage is not None and stage >= reserve_stage else 4))
        for value in required:
            model.add(present[value] == 1)
        for value in directions:
            if value == arrival:
                new = model.new_bool_var(f"birth_{t}")
                model.add(new >= present[value] - previous[value])
                model.add(new <= present[value])
                model.add(new <= 1 - previous[value])
                births[value].append(new)
            else:
                model.add(present[value] <= previous[value])
        objective.extend(1 - present[v] for v in ports)
        previous = present
    returns = []
    for value, events in births.items():
        if value in initial:
            returns.extend(events)
        else:
            used = model.new_bool_var(f"ever_admitted_{value}")
            model.add_max_equality(used, events)
            returns.append(sum(events) - used)
    model.add(sum(returns) <= return_cap)
    model.minimize(sum(objective))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 5
    status = solver.solve(model)
    return int(solver.objective_value) if status == cp_model.OPTIMAL else solver.status_name(status)


if __name__ == "__main__":
    for path in sorted(Path("../..").glob("attempts/attempt_0227*/work/anchor-*.json")):
        data = json.loads(path.read_text())
        stages = timeline(data)
        budget = data["row"][4]
        baseline = solve(stages)
        assert isinstance(baseline, int) and baseline <= budget, (path, baseline, budget)
        thresholds = []
        for return_cap in (0, 1, 2):
            lo, hi = 0, len(data["ops"]) + 1
            while lo < hi:
                cut = (lo + hi) // 2
                result = solve(stages, cut, return_cap)
                assert result == "INFEASIBLE" or isinstance(result, int), result
                if isinstance(result, int) and result <= budget:
                    hi = cut
                else:
                    lo = cut + 1
            thresholds.append(lo)
        print(path.stem, "zero-return slow-port optimum", baseline, "cap", budget,
              "first viable permanent three-cell stages at return caps 0/1/2",
              thresholds, "of", len(data["ops"]), flush=True)
