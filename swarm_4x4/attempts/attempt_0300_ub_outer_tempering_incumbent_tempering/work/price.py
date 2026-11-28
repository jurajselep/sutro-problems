"""Replay integer clique prices to bound every physical address tier."""
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from exact_alloc import extract_liveness_and_cliques

SCALE = 1_000_000


def unrestricted_bound(trace):
    count, _, _, weights, cliques, max_live = extract_liveness_and_cliques(trace)
    n_tiers = 8 if max_live <= 64 else 9
    weights = np.asarray(weights, dtype=np.int64)
    costs = weights[:, None] * np.arange(1, n_tiers + 1)
    count_x = count * n_tiers
    equalities = coo_matrix(
        (np.ones(count_x), (np.repeat(np.arange(count), n_tiers), np.arange(count_x))),
        shape=(count, count_x),
    ).tocsr()
    constraints = [(clique, tier)
                   for clique in cliques for tier in range(n_tiers)
                   if len(clique) > 2*tier+1]
    ub_col = [v*n_tiers+tier for clique, tier in constraints for v in clique]
    ub_row = np.repeat(np.arange(len(constraints)), [len(c) for c, _ in constraints])
    matrix = coo_matrix(
        (np.ones(len(ub_col), dtype=np.int64), (ub_row, ub_col)),
        shape=(len(constraints), count_x),
    ).tocsr()
    capacities = np.array([2*tier+1 for _,tier in constraints], dtype=np.int64)
    lp = linprog(costs.ravel(), A_eq=equalities, b_eq=np.ones(count),
                 A_ub=matrix, b_ub=capacities, method="highs")
    assert lp.success, lp.message
    price = np.maximum(0, -np.rint(lp.ineqlin.marginals * SCALE)).astype(np.int64)
    reduced = costs * SCALE + (matrix.T @ price).reshape(count, n_tiers)
    # All higher tiers are unpriced. Their minimum is at the first omitted tier.
    minima = np.minimum(reduced.min(axis=1), weights*(n_tiers+1)*SCALE)
    numerator = int(minima.sum() - capacities @ price)
    return (numerator + SCALE - 1) // SCALE
