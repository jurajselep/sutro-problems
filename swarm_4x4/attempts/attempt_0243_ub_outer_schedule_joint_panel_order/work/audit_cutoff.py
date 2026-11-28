"""Certify the 664 cutoff for fixed traces whose MILP stopped before optimality."""
import ast
from pathlib import Path
import re
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from inner_shear import Anchor, WORK, ea


def certificate(trace):
    count, _, _, reads, cliques, _ = ea.extract_liveness_and_cliques(trace)
    # Tier 8 absorbs all higher tiers with its capacity relaxed. This can only
    # decrease the optimum and keeps the price system small.
    tiers = 8
    scale = 10**6
    weights = np.asarray(reads)[:, None] * np.arange(1, tiers + 1)
    row_indices, col_indices, capacities = [], [], []
    for clique in cliques:
        for t in range(tiers - 1):
            cap = 2*t + 1
            if cap >= len(clique):
                break
            row_indices.extend([len(capacities)] * len(clique))
            col_indices.extend(v*tiers + t for v in clique)
            capacities.append(cap)
    n_variables = count * tiers
    capacities = np.asarray(capacities, dtype=np.int64)
    cliques_matrix = coo_matrix(
        (np.ones(len(row_indices), dtype=np.int64), (row_indices, col_indices)),
        shape=(len(capacities), n_variables),
    ).tocsc()
    assignments = coo_matrix(
        (np.ones(n_variables), (np.repeat(np.arange(count), tiers), np.arange(n_variables))),
        shape=(count, n_variables),
    ).tocsc()
    relaxation = linprog(
        weights.ravel(), A_ub=cliques_matrix, b_ub=capacities,
        A_eq=assignments, b_eq=np.ones(count), method="highs",
    )
    assert relaxation.success
    prices = np.rint(np.maximum(-relaxation.ineqlin.marginals, 0) * scale).astype(np.int64)
    # Charge each available tier its read cost plus all applicable prices.
    # Minimize that charge independently for every value, then subtract the
    # price of total capacity. Integer arithmetic validates the bound.
    reduced = weights.ravel()*scale + cliques_matrix.T @ prices
    numerator = int(reduced.reshape(count, tiers).min(axis=1).sum() - capacities @ prices)
    return (numerator + scale - 1) // scale


def main():
    anchor = Anchor(WORK / "control.ir")
    cutoff_bounds = []
    for argument in sys.argv[1:]:
        path = Path(argument)
        for line in path.read_text().splitlines():
            if not line.endswith("exact False"):
                continue
            kind, case_str = re.match(r"^(trace|matched) (\(.*?\)) (?:copies|score)", line).groups()
            case = ast.literal_eval(case_str)
            is_control = kind == "matched"
            if path.stem.startswith("opposed"):
                trace = anchor.opposed(*case, split_control=is_control)
            else:
                trace = anchor.shear(*case, projected=is_control)
            bound = certificate(trace)
            cutoff_bounds.append(bound)
            print(path.stem, kind, case, "lower_bound", bound)
    print("summary", len(cutoff_bounds), min(cutoff_bounds, default=None),
          "unresolved_at_664", sum(bound <= 664 for bound in cutoff_bounds))


if __name__ == "__main__":
    main()
