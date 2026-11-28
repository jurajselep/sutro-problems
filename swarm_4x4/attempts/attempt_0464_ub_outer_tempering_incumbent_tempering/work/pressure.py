"""Rationalized nonnegative time/tier prices from the fixed-trace LP."""
from collections import Counter
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def prices(path, parse, tier_count, scale):
    addr, code, exits = parse(Path(path).read_text())
    reads = Counter(exits)
    end = dict.fromkeys(exits, len(code))
    for u, (_, sources) in enumerate(code):
        reads.update(sources)
        for v in sources:
            end[v] = max(end.get(v, u), u)
    index = {v: i * tier_count for i, v in enumerate(addr)}
    n_cols = len(addr) * tier_count
    rows, cols, rhs, tags = [], [], [], []
    seen = set()
    for cut in range(-1, len(code)):
        live = tuple(v for v in addr if v <= cut < end[v])
        if live in seen:
            continue
        seen.add(live)
        for t in range(1, tier_count + 1):
            if len(live) <= 2 * t - 1:
                continue
            rows.extend([len(rhs)] * len(live))
            cols.extend(index[v] + t - 1 for v in live)
            rhs.append(2 * t - 1)
            tags.append((cut, t))
    matrix = coo_matrix((np.ones(len(cols)), (rows, cols)), shape=(len(rhs), n_cols)).tocsc()
    eq = coo_matrix((np.ones(n_cols), (np.repeat(np.arange(len(addr)), tier_count),
                                      np.arange(n_cols))), shape=(len(addr), n_cols)).tocsc()
    objective = [reads[v] * t for v in addr for t in range(1, tier_count + 1)]
    result = linprog(objective, A_eq=eq, b_eq=np.ones(len(addr)), A_ub=matrix, b_ub=rhs,
                     bounds=(0, 1), method='highs')
    assert result.success, result.message
    chosen = {tag: max(0, round(-p * scale)) for tag, p in zip(tags, result.ineqlin.marginals)}
    selected = {tag: p for tag, p in chosen.items() if p}
    print('reference LP', path, result.fun, 'nonzero prices', len(selected), flush=True)
    return selected
