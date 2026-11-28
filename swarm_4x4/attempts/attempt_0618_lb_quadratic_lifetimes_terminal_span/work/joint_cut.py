"""Joint transfer cut relaxation, with exact checking of its LP dual."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

from ortools.linear_solver import pywraplp

from path_certificate import transfer
from flow import probe

def columns(rows):
    out = {}
    for j, row in enumerate(rows):
        while row:
            b = row & -row
            i = b.bit_length()-1
            out[i] = out.get(i, 0) | (1 << j)
            row ^= b
    return out

def basis(cols, values):
    pivots, result = {}, []
    for v in sorted(cols, key=lambda i: (values[i], i)):
        y = cols[v]
        while y:
            p = y.bit_length()
            if p not in pivots:
                pivots[p] = y
                result.append(v)
                break
            y ^= pivots[p]
    return result

def weights(path):
    ins, *ops, outs = Path(path).read_text().splitlines()
    mem = {int(a):i for i,a in enumerate(ins.split(","))}
    size = len(mem)
    count = Counter()
    for t,line in enumerate(ops):
        _, args = line.split()
        d,*src = map(int, args.split(","))
        count.update(mem[a] for a in src)
        mem[d] = size+t
    count.update(mem[int(a)] for a in outs.split(","))
    return [count[i] for i in range(size+len(ops))]

def scan(path, kind):
    meta = probe(Path(path))
    costs = weights(path)
    demands = []
    for r in meta["rows"]:
        if r[kind] > 25:
            t = r["t"]
            _, _, _, _, rows, _ = transfer(path, t)
            demands.append((columns(rows), r[kind]))
    solver = pywraplp.Solver.CreateSolver("GLOP")
    variables = [solver.NumVar(0, 1, f"h{i}") for i in range(len(costs))]
    solver.Minimize(sum(x*w for x,w in zip(variables,costs)))
    constraints = {}
    while True:
        assert solver.Solve() == solver.OPTIMAL
        values = [v.solution_value() for v in variables]
        added = False
        for cols, k in demands:
            ids = basis(cols,values)[:k]
            assert len(ids) == k
            key = tuple(sorted(ids))
            if sum(values[i] for i in ids) < k-25-1e-6 and key not in constraints:
                constraints[key] = solver.Add(sum(variables[i] for i in ids) >= k-25)
                added = True
        if not added:
            break
    incoming = Counter()
    total = Fraction()
    active = 0
    for ports, constraint in constraints.items():
        y = Fraction(constraint.dual_value()).limit_denominator(1024)
        assert y >= 0
        if y:
            active += 1
            total += y*(len(ports)-25)
            for v in ports:
                incoming[v] += y
    for v,w in enumerate(costs):
        total -= max(0, incoming[v]-w)
    assert abs(total - solver.Objective().Value()) < 1e-6
    return str(total), active, max(r[kind] for r in meta["rows"])-25

if __name__ == "__main__":
    for path in sys.argv[1:]:
        print(path, "coordinate", scan(path,"joint"), "occurrence", scan(path,"transfer"), flush=True)
