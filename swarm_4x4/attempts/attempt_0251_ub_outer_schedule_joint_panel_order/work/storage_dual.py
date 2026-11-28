"""Derive integer storage lower bounds from LP capacity prices."""

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from joint_profiles import ssa_ids


def priced_bound(reads, cliques, tier_count, scale=1024):
    n = len(reads)
    columns = n*tier_count
    costs = [w*t for w in reads for t in range(1,tier_count+1)]
    rows = []
    matrix_row, matrix_col = [], []
    for clique in cliques:
        ids = tuple(ssa_ids(clique))
        for t in range(tier_count):
            cap = 2*t+1
            if len(ids) <= cap:
                continue
            matrix_row.extend([len(rows)]*len(ids))
            matrix_col.extend(v*tier_count+t for v in ids)
            rows.append((ids,t,cap))
    inequalities = coo_matrix((np.ones(len(matrix_col)),(matrix_row,matrix_col)),
                              shape=(len(rows),columns)).tocsc()
    equalities = coo_matrix((np.ones(columns),
                             (np.repeat(np.arange(n),tier_count),np.arange(columns))),
                            shape=(n,columns)).tocsc()
    solution = linprog(costs, A_ub=inequalities, b_ub=[cap for _,_,cap in rows],
                       A_eq=equalities, b_eq=np.ones(n), bounds=(0,None),
                       method="highs")
    if not solution.success:
        return None

    adjusted = [scale*c for c in costs]
    priced = []
    fixed_charge = 0
    for (ids,t,cap), marginal in zip(rows,solution.ineqlin.marginals):
        price = max(0, int(round(-float(marginal)*scale)))
        if price:
            priced.append((ids,t,cap,price))
            fixed_charge += cap*price
            for v in ids:
                adjusted[v*tier_count+t] += price
    estimate = -fixed_charge
    excess = []
    for v in range(n):
        a = adjusted[v*tier_count:(v+1)*tier_count]
        least = min(a)
        estimate += least
        excess.append([cost-least for cost in a])
    return estimate, excess, priced


def install_bound(model, x, reads, cliques, tier_count, cap, scale=1024):
    result = priced_bound(reads,cliques,tier_count,scale)
    if result is None:
        print("capacity LP failed",flush=True)
        return True
    estimate, excess, priced = result
    slack = cap*scale-estimate
    print("dual",estimate,"scale",scale,"slack",slack,flush=True)
    if slack < 0:
        return False
    terms = []
    forbidden = 0
    locked = 0
    for v,costs in enumerate(excess):
        for t,extra in enumerate(costs):
            if extra > slack:
                model.add(x[v][t] == 0)
                forbidden += 1
            elif extra:
                terms.append(extra*x[v][t])
    for ids,t,capacity,price in priced:
        occupied = sum(x[v][t] for v in ids)
        if price > slack:
            model.add(occupied == capacity)
            locked += 1
        else:
            terms.append(price*(capacity-occupied))
    if terms:
        model.add(sum(terms) <= slack)
    print("dual reductions",forbidden,locked,flush=True)
    return True
