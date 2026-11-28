"""Small-order independent reference using the interval cliques of each full trace."""
from itertools import islice
from random import Random
import subprocess

from ortools.sat.python import cp_model
from search import WORK, ea


def legal_orders(pg, left, right):
    dependencies = [{v-32 for v in op.srcs if v >= left+32} for op in pg.ops[left:right]]

    def walk(path, todo):
        if not todo:
            yield path
        for i in sorted(todo):
            if not dependencies[i-left] & todo:
                yield from walk(path+(i,), todo-{i})

    yield from walk((), set(range(left,right)))


def score(pg, order, tiers, mutable):
    trace = ea.canonicalize_ssa(ea.SSAProgram([pg.ops[i] for i in order], pg.outputs))
    _,birth,end,reads,cliques,_ = ea.extract_liveness_and_cliques(trace)
    names = tuple(range(32)) + tuple(32+i for i in order)
    model = cp_model.CpModel()
    variables = {v:[model.new_bool_var(f"tier_{v}_{t}") for t in range(1,8)]
                 for v,name in enumerate(names) if name in mutable}
    for row in variables.values():
        model.add_exactly_one(row)
    for clique in cliques:
        for tier in range(1,8):
            occupied = sum(v not in variables and tiers[names[v]] == tier for v in clique)
            model.add(sum(variables[v][tier-1] for v in clique if v in variables)
                      <= 2*tier-1-occupied)
    frozen = sum(reads[v]*tiers[name] for v,name in enumerate(names) if v not in variables)
    model.minimize(frozen + sum(reads[v]*tier*b for v,row in variables.items()
                                for tier,b in enumerate(row,1)))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    status = solver.solve(model)
    if status == cp_model.INFEASIBLE:
        return None
    assert status == cp_model.OPTIMAL
    return int(solver.objective_value),sum(e-b for b,e in zip(birth,end))


def main():
    pg,addresses = ea.parse_ir_to_ssa((WORK/"control.ir").read_text())
    n,birth,end,reads,_,_ = ea.extract_liveness_and_cliques(pg)
    m = len(pg.ops)
    tiers = [ea.addr_cost(addresses[v]) for v in range(n)]
    prefix = [*zip(birth,end,reads,tiers)]
    prefix += [(len(s),*s) for op in pg.ops for s in [tuple(dict.fromkeys(op.srcs))]]
    cases = []
    expected = []
    num_orders = 0
    rng = Random(503)
    for left in rng.sample(range(m-5),25):
        right = left+6
        orders = list(islice(legal_orders(pg,left,right),26))
        if len(orders)>25:
            continue
        eligible = [v for v in range(n) if birth[v]<=left<end[v]]
        incoming = rng.sample(eligible,2)
        mutable = set(incoming) | set(range(32+left,32+right))
        exact = [score(pg,tuple(range(left))+o+tuple(range(right,m)),tiers,mutable)
                 for o in orders]
        exact = [x for x in exact if x is not None]
        num_orders += len(orders)
        best = min(exact)
        for cap in (best[0]-1,best[0]):
            cases.append((left,right,cap,1000000,-1,0,0,0,99,len(incoming),
                          *incoming,0,1,left,right))
            expected.append(-1 if cap<best[0] else best[0])
    rows = [(n,m,len(cases)),*prefix,*cases]
    data = "".join(" ".join(map(str,row))+"\n" for row in rows)
    result = subprocess.check_output([WORK/"frontier_v4"],input=data,text=True)
    actual = [list(map(int,line.split())) for line in result.splitlines()]
    assert len(actual) == len(expected)
    assert all(row[4]==0 for row in actual)
    assert [row[5] for row in actual] == expected
    print(f"{len(cases)} cutoff cases, {num_orders} independently optimized legal orders: all matched")


if __name__ == "__main__":
    main()
