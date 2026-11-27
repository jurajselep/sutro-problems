"""Pin each native survivor into the integrator model, then add the nine-cell cut."""
import os
from pathlib import Path

root = Path(__file__).resolve().parents[1]
parent = next(root.parent.glob("attempt_0042_lb_integrator_*"))
source = (parent / "work/probe.py").read_text().split("m.minimize(")[0]
os.environ.update(GENERAL="1", SLACK="1", CHEAP="4")
scope = {"__name__": "__main__"}
exec(compile(source, str(parent / "work/probe.py"), "exec"), scope)
m, cp_model, N, M, Q, E, P, c, t0, D = [
    scope[name] for name in ("m", "cp_model", "N", "M", "Q", "E", "P", "c", "t0", "D")
]
cost = sum(N + M + Q + E)
m.minimize(cost)
solver = cp_model.CpSolver()
solver.parameters.num_workers = 1

def solve(model):
    status = solver.solve(model)
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return solver.status_name(status), int(solver.objective_value)
    return solver.status_name(status),

def add_nine_cut(model):
    slack = model.new_bool_var("nine_cell_charge_slack")
    model.add(528 + 5*c <= 2*t0 + 2*M[3] + 4*P).only_enforce_if(slack)
    model.add(398 + 5*c <= 2*N[0] + 2*M[3] + 8*P).only_enforce_if(slack.Not())

for row in (root / "work/rust-430.txt").read_text().splitlines():
    pinned = m.clone()
    for var, val in zip((c, P, N[2], M[2], Q[2], t0), map(int, row.split())):
        pinned.add(var == val)
    pinned.add(cost <= 430)
    before = solve(pinned)
    add_nine_cut(pinned)
    print(row, before, "->", solve(pinned))

add_nine_cut(m)
print("Nine-cell optimum:", solve(m))
print("P,c", solver.value(P), solver.value(c))
for threshold, items in zip(scope["stages"], zip(N, M, Q, E)):
    print(threshold, *(solver.value(v) for v in items))
