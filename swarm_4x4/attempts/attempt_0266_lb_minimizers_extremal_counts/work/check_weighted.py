"""Check the weighted contradiction conditional on the peer transfer hypotheses."""
from z3 import Ints, SolverFor, unsat

for d, p, exceptions in ((48, 37, 0), (46, 38, 1)):
    paths = d - p
    delta, losses, cycle_vertices, exceptional_paths, exceptional_cycles = Ints(
        "delta losses cycle_vertices exceptional_paths exceptional_cycles")
    model = SolverFor("QF_LIA")
    model.add(delta >= 0, losses >= 0, cycle_vertices >= 0,
              exceptional_paths >= 0, exceptional_cycles >= 0)
    model.add(exceptional_paths + exceptional_cycles <= exceptions)
    model.add(cycle_vertices + 2 * paths + exceptional_paths <= d)
    model.add(30 * delta - 4 * losses <=
              9 * cycle_vertices + 30 * exceptional_paths + 8 * exceptional_cycles)
    model.push()
    model.add(840 + 2 * losses <= 15 * (d + delta))
    outcome = model.check()
    assert outcome == unsat
    model.pop()
    # An arithmetic control for this upper budget with no transfer lower bound.
    model.add(delta == 0, losses == 0, cycle_vertices == 0)
    assert str(model.check()) == "sat"
    print(f"P={p}, D={d}, exceptional pairs <= {exceptions}: {outcome} conditional on transfer")
