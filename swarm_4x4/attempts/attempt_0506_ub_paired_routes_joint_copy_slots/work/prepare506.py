"""Select a frozen-order 665 witness with cheap-tier space near the bridge."""
from collections import Counter
import json

import numpy as np

from budget_master import enumerate_routes
from crossings import guides
from handoff import lp_prices, read_overlap
from ortools.sat.python import cp_model
from search_scipy import Model, N, T, W, dyadic_bound, ea
from semantic_scout import Trace, gaps


def main():
    seed = W/'control.ir'
    trace = Trace(seed)
    program, _ = ea.parse_ir_to_ssa(seed.read_text())
    extra = Counter()
    gap = copies = 0
    for i, op in enumerate(program.ops):
        if op.code == 'copy':
            copies += 1
            continue
        extra[i] = max(0, (3 if 86<=gap<=110 else 1)-copies)
        gap += 1
        copies = 0
    extra[len(program.ops)] = 1
    model = Model(seed, extra)
    model.add_paths(model.baseline)
    warm = max((g.warm(model,trace.order) for g in guides()),
               key=lambda p:dyadic_bound(model,p,3)[0])
    prices,bound,iterations,stage = lp_prices(model,warm,3,665,55)
    _,ready,truncated = enumerate_routes(model,prices,3,665,5500)
    print('menu',bound,iterations,stage,ready,len(model.columns),truncated,flush=True)
    assert ready
    matrix = model.matrix().tocsr()
    cp = cp_model.CpModel()
    chosen = [cp.new_bool_var(f'r{i}') for i in range(len(model.columns))]
    occupancy = {}
    for r in range(matrix.shape[0]):
        ids = tuple(matrix.indices[matrix.indptr[r]:matrix.indptr[r+1]])
        if r < N:
            cp.add_exactly_one(chosen[i] for i in ids)
        elif model.price_required[r-N] or len(ids)>model.cap[r-N]:
            lo,hi = occupancy.setdefault(ids,(0,len(ids)))
            occupancy[ids] = max(lo,int(model.price_required[r-N])),min(hi,int(model.cap[r-N]))
    for ids,(lo,hi) in occupancy.items():
        cp.add_linear_constraint(sum(chosen[i] for i in ids),lo,hi)
    cp.add(cp_model.LinearExpr.weighted_sum(chosen,model.costs)<=665)
    prior = [i for i,(r,path) in enumerate(model.columns)
             if path==bytes(model.baseline[r,model.birth[r]:model.last[r]+1])]
    assert len(prior)==N
    # Reserve room before the last-3,1 and first-3,0 product. Prefer an
    # additional genuine fork to parking a replica that never serves a read.
    cuts = [cuts[0] for (p,q),cuts in gaps(model,trace.order).items()
            if q in [('C',13,8),('C',12,8),('C',4,8),('C',8,8)]]
    weights = []
    for r,path in model.columns:
        low = sum((path[c-model.birth[r]]&3).bit_count()
                  for c in cuts if model.birth[r]<=c<=model.last[r])
        fork = r<32 and read_overlap(model,r,path)
        weights.append(8*low-3*int(fork))
    selected = set(prior)
    for i,x in enumerate(chosen):
        cp.add_hint(x,int(i in selected))
    cp.minimize(cp_model.LinearExpr.weighted_sum(chosen,weights))
    solver=cp_model.CpSolver()
    solver.parameters.num_search_workers=1
    solver.parameters.random_seed=506
    solver.parameters.max_time_in_seconds=14
    status=solver.solve(cp)
    print('integral',solver.status_name(status),solver.objective_value,solver.best_objective_bound,flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    route=[model.columns[i] for i,x in enumerate(chosen) if solver.value(x)]
    ir=model.emit(route)
    score=ea.verify_and_score_ir(ir)
    assert score==sum(model.costs[i] for i,x in enumerate(chosen) if solver.value(x))
    print('score',score,'forks',[trace.keys[r] for r,p in route if r<32 and read_overlap(model,r,p)],
          'objective',sum(weights[i] for i in prior),'->',solver.objective_value,flush=True)
    (W/'prepared.ir').write_text(ir)
    (W/'prepared.json').write_text(json.dumps({
              'extra':dict(extra),'routes':[(r,list(p)) for r,p in route]})+'\n')


if __name__=='__main__':
    main()
