"""Independent reconstruction of attempt 0032 and fixed-cost projections."""
import argparse
import json
from itertools import groupby
from ortools.sat.python import cp_model

TIERS = (0, 1, 4, 9, 16, 25)
DIM = (0, 8, 12, 16, 16, 20, 20, 24, 24, 24, 28, 28, 28, 32, 32, 32, 32)


def construct(args):
    m = cp_model.CpModel()
    v = {f"{k}{s}": m.new_int_var(0, 200, f"{k}{s}") for k in "NMQE" for s in TIERS}
    p = v["P"] = m.new_int_var(30, 100, "P")
    c = v["c"] = m.new_int_var(0, 32, "c")
    a = v["a"] = m.new_int_var(0, 100, "a")
    all_touched = m.new_bool_var("all_touched")
    m.add(c == 0).only_enforce_if(all_touched)
    m.add(c >= 1).only_enforce_if(~all_touched)
    m.add(p >= 33).only_enforce_if(~all_touched)
    if args.two:
        twice = m.new_bool_var("two_untouched")
        m.add(c >= 2).only_enforce_if(twice)
        m.add(c <= 1).only_enforce_if(~twice)
        m.add(p >= 34).only_enforce_if(twice)
    for i, s in enumerate(TIERS):
        n, r, q, e = (v[f"{k}{s}"] for k in "NMQE")
        m.add(e >= max(0, 16-s))
        m.add(4*n+r >= 4*(32-s))
        m.add(n+c >= 32-s)
        if i:
            for k in "NMQE":
                m.add(v[f"{k}{TIERS[i-1]}"] >= v[f"{k}{s}"])
        if s in (4, 9, 16):
            m.add(n+r+q+e >= 52-2*s)
        if s in args.arrival:
            for k, dim in enumerate(DIM):
                def table_row(q_count):
                    tail = min(max(0, DIM[16-k-e]+e-s-q_count)
                               for e in range(min(s+q_count, 16-k)+1))
                    return max(0, dim-s) + tail + 2*(32-s)
                table = [table_row(j) for j in range(201)]
                assert all(a >= b for a, b in zip(table, table[1:]))
                for bound, run in groupby(enumerate(table), key=lambda row: row[1]):
                    last, _ = list(run)[-1]
                    if last == 200:
                        m.add(3*n+r >= bound)
                    else:
                        early = m.new_bool_var(f"arrival_{s}_{k}_le_{last}")
                        m.add(q <= last).only_enforce_if(early)
                        m.add(q > last).only_enforce_if(~early)
                        m.add(3*n+r >= bound).only_enforce_if(early)
    m.add(3*v["N4"]+v["M4"]+3*v["Q4"] >= 93)
    m.add(3*v["N4"]+v["M4"]+4*v["Q4"] >= 95)
    m.add(v["M0"] >= 2*p)
    m.add(v["M1"] >= p)
    m.add(v["Q0"] >= 64)
    m.add(v["Q0"] >= p+32)
    m.add(v["Q1"] >= 32)
    t0 = sum(v[f"{k}0"] for k in "NMQ")
    m.add(t0 + 2*p >= 240)
    m.add(480+5*c <= 4*(32+a)+8*p)
    m.add(t0 >= 2*(p+32+a))
    for s in args.cover:
        m.add(544+5*c <= 2*(t0+v[f"M{s}"]+s)+4*p)
    if getattr(args, "weighted", False):
        m.add(2*p+64 <= v["Q0"]+2*v["Q1"])
    cost = sum(v[f"{k}{s}"] for k in "NMQE" for s in TIERS)
    return m, v, cost


def solve(model, variables, expression, maximize=False):
    (model.maximize if maximize else model.minimize)(expression)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 15
    status = solver.solve(model)
    if status != cp_model.OPTIMAL:
        raise RuntimeError(solver.status_name(status))
    return solver.value(expression), {k: solver.value(x) for k, x in variables.items()}


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("--arrival", type=int, nargs="*", default=[])
    cli.add_argument("--cover", type=int, nargs="*", default=[4])
    cli.add_argument("--two", action="store_true")
    cli.add_argument("--weighted", action="store_true")
    cli.add_argument("--min-only", action="store_true")
    args = cli.parse_args()
    model, v, cost = construct(args)
    optimum, witness = solve(model, v, cost)
    print(json.dumps(dict(optimum=optimum, witness=witness)), flush=True)
    if not args.min_only:
        model.add(cost == optimum)
        for k, x in v.items():
            print(json.dumps(dict(count=k, minimum=solve(model,v,x)[0],
                                  maximum=solve(model,v,x,True)[0])), flush=True)
