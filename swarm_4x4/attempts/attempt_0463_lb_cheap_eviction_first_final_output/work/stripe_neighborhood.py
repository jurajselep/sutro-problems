"""Can eight arbitrary replacements over the doubled coordinate basis violate the joint cut?"""
from collections import Counter
from itertools import permutations
import json

from ortools.sat.python import cp_model

from koszul import HERE, active, bound
from separate import activation, scalar_floors, verify


def main():
    triples = [(18, 260, 576), (51007, 24955, 13837)]
    triples += [(1, 2, 16), (1, 32, 1024)]
    coordinates = [1 << i for i in range(16)] * 2
    permutations4 = [sum(1 << (4*i + j) for i, j in enumerate(perm))
                     for perm in permutations(range(4))]
    # Invertible permutation characters require precisely eight additional active
    # products each, so every extra tag must pass every permutation character.
    options = [tag for tag in range(1, 1 << 16)
               if all(activation(perm, tag) for perm in permutations4)]
    constraints = {}
    floors = scalar_floors()
    for mask, floor in enumerate(floors):
        need = floor - 2 * mask.bit_count()
        if need > 0:
            ports = tuple(i for i, tag in enumerate(options) if activation(mask, tag))
            constraints[ports] = max(need, constraints.get(ports, 0))
    print("options", len(options), "distinct constraints", len(constraints), flush=True)
    for triple in triples:
        joint, scalar = bound(triple)
        model = cp_model.CpModel()
        mult = [model.new_int_var(0, 8, f"n_{tag}") for tag in options]
        model.add(sum(mult) == 8)
        for ports, need in constraints.items():
            model.add(sum(mult[i] for i in ports) >= need)
        visible = [i for i, tag in enumerate(options) if active([tag], triple)]
        model.minimize(sum(mult[i] for i in visible))
        solver = cp_model.CpSolver()
        solver.parameters.num_workers = 1
        solver.parameters.max_time_in_seconds = 15
        status = solver.solve(model)
        result = dict(triple=triple, joint=joint, scalar_sum=scalar,
                      status=solver.status_name(status))
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            tags = coordinates + [tag for i, tag in enumerate(options)
                                  for _ in range(solver.value(mult[i]))]
            assert verify(tags, floors) == 0
            result.update(active=active(tags, triple), extra=tags[32:])
            if result["active"] < joint:
                (HERE / "separating_stripe.json").write_text(json.dumps(result) + "\n")
        print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
