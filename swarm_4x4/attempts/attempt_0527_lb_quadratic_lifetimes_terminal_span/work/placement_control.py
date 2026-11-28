"""Find a distributed seven-input cut over all address-safe commutations."""
from itertools import combinations
from pathlib import Path
import sys

from ortools.sat.python import cp_model
from unopened_completion import build, probe


def blockers(path):
    _, _, args, _, dsts, _, _ = build(path)
    writer = {}
    readers = {}
    predecessors = {}
    for gate, sources in args.items():
        dst = dsts[gate]
        required = set(readers.get(dst, ()))
        if dst in writer:
            required.add(writer[dst])
        for src, addr in sources:
            if src > 0:
                required.add(src)
            if addr != dst:
                readers.setdefault(addr, []).append(gate)
        readers[dst] = []
        writer[dst] = gate
        predecessors[gate] = required
    originals = {g: {v for v, _ in srcs if v < 0} for g, srcs in args.items()}
    return originals, predecessors


def panel(v):
    i = -v - 1
    return i % 4 if i < 16 else (i - 16) // 4


def pair_blockers(originals, predecessors):
    """Maximal order ideal excluding reads of each pair from different panels."""
    witness = (0, None)
    for left, right in combinations(range(-32, 0), 2):
        if panel(left) == panel(right):
            continue
        seen, excluded = set(), set()
        for g, read in originals.items():
            if left in read or right in read or excluded & predecessors[g]:
                excluded.add(g)
            else:
                seen.update(read)
        if len(seen) > witness[0]:
            witness = (len(seen), (-left - 1, -right - 1))
    return witness


def solve(path, output):
    originals, predecessors = blockers(path)
    maximum = pair_blockers(originals, predecessors)
    model = cp_model.CpModel()
    before = {g: model.new_bool_var(f"before_{g}") for g in originals}
    for g, required in predecessors.items():
        for r in required:
            model.add_implication(before[g], before[r])
    opened = {}
    for v in range(-32, 0):
        opened[v] = model.new_bool_var(f"opened_{-v - 1}")
        model.add_max_equality(opened[v], [before[g] for g, vs in originals.items() if v in vs])
    model.add(sum(opened.values()) == 25)
    for k in range(4):
        model.add(sum(x for v, x in opened.items() if panel(v) == k) >= 2)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = 2
    solver.parameters.num_search_workers = 1
    status = solver.solve(model)
    print(f"{path.name}: max original reads with one cross-panel pair unopened "
          f"= {maximum}, CP-SAT {solver.status_name(status)}", flush=True)
    if maximum[0] < 25:
        assert status == cp_model.INFEASIBLE
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        lines = path.read_text().splitlines()
        cut = [g for g in before if solver.value(before[g])]
        remainder = [g for g in before if not solver.value(before[g])]
        order = cut + remainder
        assert len(lines) == len(order) + 2
        target = Path(output)
        target.write_text("\n".join([lines[0], *(lines[g] for g in order), lines[-1]]) + "\n")
        assert build(target)[0] == build(path)[0]
        assert probe(target)["strict"] > 0
    return status


if __name__ == "__main__":
    solve(Path(sys.argv[1]), sys.argv[2])
