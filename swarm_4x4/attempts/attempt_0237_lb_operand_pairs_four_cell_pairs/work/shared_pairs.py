"""Require one shared pair option per MUL across all four block matchings."""
import json
from pathlib import Path
import sys

from ortools.sat.python import cp_model

from slice_hall import coefficient, stage_events


def run(events, coords):
    model = cp_model.CpModel()
    by_demand = [[] for _ in coords]
    for e, options in enumerate(events):
        masks = {sum(coefficient(u, v, i, j) << k for k, (i, j) in enumerate(coords))
                 for u, v in options}
        maximal = []
        for mask in sorted(masks, key=lambda m: (-m.bit_count(), m)):
            if not any(mask & other == mask for other in maximal):
                maximal.append(mask)
        choices = [model.new_bool_var(f'pair_{e}_{o}') for o in range(len(maximal))]
        model.add_exactly_one(choices)
        for k in range(4):
            block_vars = []
            for d in range(16*k, 16*(k+1)):
                available = [choice for choice, mask in zip(choices, maximal) if mask >> d & 1]
                if available:
                    use = model.new_bool_var(f'match_{e}_{d}')
                    model.add(use <= sum(available))
                    by_demand[d].append(use)
                    block_vars.append(use)
            model.add_at_most_one(block_vars)
    for demand in by_demand:
        model.add_exactly_one(demand)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.random_seed = 237
    solver.parameters.max_time_in_seconds = 4
    status = solver.solve(model)
    return solver.status_name(status)


root = Path(sys.argv[1])
labels = json.loads(Path('work/relabel.json').read_text())['anchor-168 retimed']['labels']
covers = json.loads(Path('work/cover.json').read_text())['anchor-176 retimed'][1]
blocks168 = [([labels[4*i+k] for i in range(4)], [labels[16+4*k+j] for j in range(4)])
             for k in range(4)]
for row, blocks in ((168, blocks168), (176, covers)):
    coords = [(i, j) for a, b in blocks for i in a for j in b]
    events = stage_events(json.loads((root/f'anchor-{row}.json').read_text()), 'retimed')
    print(row, run(events, coords), flush=True)
