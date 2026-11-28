"""Find a multiply where both operand routes retain useful overlapping replicas."""
import argparse
from collections import Counter, defaultdict

import numpy as np
from ortools.sat.python import cp_model

from budget_master import enumerate_routes
from crossings import guides
from handoff import lp_prices
from search_scipy import Model, N, T, W, dyadic_bound, ea
from semantic_scout import Trace


def serving_at(model, root, route):
    future = 0
    start = int(model.birth[root])
    for index in range(len(route)-1,-1,-1):
        mask = route[index]
        future &= mask
        if model.reads[root,start+index]:
            future |= mask & -mask
        if future.bit_count() > 1:
            yield start+index


def solve_joint(model, cap, mode):
    matrix = model.matrix().tocsr()
    cp = cp_model.CpModel()
    choose = [cp.new_bool_var(f'r{i}') for i in range(matrix.shape[1])]
    for r in range(matrix.shape[0]):
        ids = matrix.indices[matrix.indptr[r]:matrix.indptr[r+1]]
        if r < N:
            cp.add_exactly_one(choose[i] for i in ids)
        else:
            limit = int(model.cap[r-N])
            minimum = int(model.price_required[r-N])
            if minimum or len(ids)>limit:
                cp.add_linear_constraint(sum(choose[i] for i in ids),minimum,limit)
    score = cp_model.LinearExpr.weighted_sum(choose,model.costs)
    cp.add(score<=cap)
    forks = defaultdict(list)
    for i,(root,route) in enumerate(model.columns):
        if root<32:
            for k in serving_at(model,root,route):
                forks[root,k].append(choose[i])
    anchors = {}
    if mode == 'multiply':
        for cut,event in enumerate(model.events):
            if event and event[0]=='mul':
                a,b = event[-1]
                if not forks[a,cut] or not forks[b,cut]:
                    continue
                anchor = cp.new_bool_var(f'anchor_{cut}')
                cp.add(sum(forks[a,cut])>=anchor)
                cp.add(sum(forks[b,cut])>=anchor)
                anchors[cut] = anchor
    else:
        for cut in range(model.cuts):
            left = {x for r in range(16) for x in forks[r,cut]}
            right = {x for r in range(16,32) for x in forks[r,cut]}
            if not left or not right:
                continue
            anchor = cp.new_bool_var(f'anchor_{cut}')
            cp.add(sum(sorted(left,key=lambda x:x.index))>=anchor)
            cp.add(sum(sorted(right,key=lambda x:x.index))>=anchor)
            anchors[cut] = anchor
    print('eligible anchor events',list(anchors),flush=True)
    if not anchors:
        return
    cp.add(sum(anchors.values())>=1)
    cp.maximize(sum(anchors.values()))
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    solver.parameters.max_time_in_seconds = 8
    solver.parameters.random_seed = 442
    status = solver.solve(cp)
    print('integral',solver.status_name(status),flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    chosen = [col for i,col in enumerate(model.columns) if solver.value(choose[i])]
    ir = model.emit(chosen)
    cost = ea.verify_and_score_ir(ir)
    assert cost == solver.value(score)
    print('anchors',[(k,model.events[k]) for k,v in anchors.items() if solver.value(v)],flush=True)
    (W/f'synchronized_{mode}_{cost}.ir').write_text(ir)
    return cost


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('--mode',choices=('multiply','cut'),default='multiply')
    args = cli.parse_args()
    control = Trace(W/'control.ir')
    seed = W/'synchronized_arithmetic.ir'
    seed.write_text(control.emit(control.order,control.ops))
    for slots in (1,2):
        m = Model(seed,Counter({i:(slots if i>=55 else 1) for i in range(113)}))
        warm = max((g.warm(m,control.order) for g in guides()),
                   key=lambda p:dyadic_bound(m,p,3)[0])
        dual,bound,iterations,_ = lp_prices(m,warm,3,665,60)
        _, ready, truncated = enumerate_routes(m,dual,3,665,3000)
        print('synchronized menu',slots,bound,iterations,len(m.columns),truncated,ready,flush=True)
        if ready and solve_joint(m,665,args.mode) is not None:
            break


if __name__=='__main__':
    main()
