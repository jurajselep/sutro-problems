"""Find the exact minimum R25 on a fixed trace with a suffix quadratic pair."""
import sys
from itertools import combinations
from pathlib import Path

from ortools.graph.python import min_cost_flow
from ortools.sat.python import cp_model

from channel_probe import certify, critical_cut, handles, replay

sys.path.insert(0, str(next(Path("..").glob("attempt_0337_*/work")).resolve()))
from nested_residency import Trace


def min_high(trace, forced):
    """A capacity-25 interval flow chooses the versions that remain cheap."""
    end = 2 * len(trace.ops) + 2
    flow = min_cost_flow.SimpleMinCostFlow()
    for tick in range(end):
        flow.add_arc_with_capacity_and_unit_cost(tick, tick + 1, 25, 0)
    for j, version in enumerate(trace.versions):
        if j not in forced:
            flow.add_arc_with_capacity_and_unit_cost(
                version.birth, version.last + 1, 1, -version.reads)
    flow.set_node_supply(0, 25)
    flow.set_node_supply(end, -25)
    assert flow.solve() == flow.OPTIMAL
    return trace.total + flow.optimal_cost()


def exact_color(trace, pair_choices, best_r25):
    """Within the exact R25 face, minimize score using per-tier capacities."""
    model = cp_model.CpModel()
    tiers = range(1, 9)
    assign = [[model.new_bool_var(f"v{j}t{t}") for t in tiers]
              for j in range(len(trace.versions))]
    high = [sum(row[5:]) for row in assign]
    for row in assign:
        model.add_exactly_one(row)
    ticks = sorted({v.birth for v in trace.versions})
    for tick in ticks:
        live = [j for j, v in enumerate(trace.versions) if v.birth <= tick <= v.last]
        for t in tiers:
            model.add(sum(assign[j][t - 1] for j in live) <= 2 * t - 1)
    model.add(sum(v.reads * high[j] for j, v in enumerate(trace.versions)) == best_r25)
    if pair_choices:
        witness = []
        for step, (a, b) in pair_choices:
            selected = model.new_bool_var(f"pair_at_{step}")
            model.add(high[a] == 1).only_enforce_if(selected)
            model.add(high[b] == 1).only_enforce_if(selected)
            witness.append(selected)
        model.add_bool_or(witness)
    model.minimize(sum(t * v.reads * assign[j][t - 1]
                       for j, v in enumerate(trace.versions) for t in tiers))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = 8
    status = solver.solve(model)
    print("exact score solve", solver.status_name(status), solver.objective_value,
          "dual score bound", solver.best_objective_bound, flush=True)
    assert status in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    last = {}
    addresses = []
    for v, row in zip(trace.versions, assign):
        t = next(t for t in tiers if solver.value(row[t - 1]))
        addr = next(a for a in range((t - 1) ** 2 + 1, t**2 + 1)
                    if last.get(a, -1) < v.birth)
        addresses.append(addr)
        last[addr] = v.last
    return trace.render(addresses)


def main(path):
    certify(path)
    _, ops, _, _, _, _ = replay(path)
    trace = Trace(path.read_text())
    # Recoloring keeps the pure-read rank profile unchanged.
    cut, _ = critical_cut(ops)
    eligible = [(i + 1, tuple(trace.ops[i][2])) for i in range(cut, len(ops))
                if ops[i][0] in ("add", "sub") and not handles(ops[i][3])]
    minimum = min_high(trace, set())
    detailed = [(step, ports, min_high(trace, set(ports))) for step, ports in eligible]
    best = min(score for _, _, score in detailed)
    winners = [(step, pair) for step, pair, score in detailed if score == best]
    print(path.name, "unrestricted minimum", minimum, "pair-conditioned minimum", best,
          "eligible gates", len(eligible), "minimizing steps", [step for step, _ in winners],
          "minima by step", [(step, score) for step, _, score in detailed], flush=True)
    if len(eligible) >= 2:
        two_pair_minimum = min(
            min_high(trace, set(pair_a) | set(pair_b))
            for (_, pair_a), (_, pair_b) in combinations(eligible, 2))
        print("two-pair minimum", two_pair_minimum, flush=True)
    for stem, pairs, budget in (("allocation_control", [], minimum),
                                ("allocation_paired", winners, best)):
        out = Path("work") / (stem + ".ir")
        out.write_text(exact_color(trace, pairs, budget))
        rows, _ = certify(out)
        assert rows[1][2] == budget
        assert not pairs or rows[1][3]


if __name__ == "__main__":
    main(Path(sys.argv[1]))
