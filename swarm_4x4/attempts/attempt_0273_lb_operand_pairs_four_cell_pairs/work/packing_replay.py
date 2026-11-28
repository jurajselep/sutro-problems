"""Independent exact set-packing check for anchor 176."""
from itertools import combinations
from ortools.sat.python import cp_model

from exterior_probe import ANCHORS, json, stage_events, support
from partner_quotient import partners


def main():
    data = json.loads((ANCHORS / "anchor-176.json").read_text())
    adjacency = partners(stage_events(data, "retimed"))
    rectangles = set()
    for left in combinations(range(32), 4):
        right_space = adjacency[left[0]] & adjacency[left[1]] & adjacency[left[2]] & adjacency[left[3]]
        if right_space.bit_count() >= 4:
            left_mask = sum(1 << i for i in left)
            for right in combinations(support(right_space), 4):
                rectangles.add(left_mask | sum(1 << i for i in right))
    print("Rectangle masks:", len(rectangles), flush=True)
    # Peel vertices of low degree first to index only covers of the rarest ones.
    by_vertex = [[] for _ in range(32)]
    model = cp_model.CpModel()
    for mask in sorted(rectangles):
        choice = model.new_bool_var("")
        for v in support(mask):
            by_vertex[v].append(choice)
    for choices in by_vertex:
        model.add_exactly_one(choices)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 20
    result = solver.solve(model)
    print(solver.status_name(result), "branches", solver.num_branches, flush=True)


if __name__ == "__main__":
    main()
