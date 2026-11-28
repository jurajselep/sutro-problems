"""Minimum copies for each pair of fork requirements at cost 665."""
import numpy as np

from budget_master import Model, SCALE, W, enumerate_routes, solve
from semantic_scout import shape


def main():
    seed = W/'pairs_000_seed.ir'
    dual = np.load(W/'tie_pairs_000_dual.npy')
    model = Model(seed, shape(seed))
    bound, ready, truncated = enumerate_routes(model, dual, 3, 665, 3000)
    assert (bound, ready, truncated, len(model.columns)) == (665*SCALE, True, 0, 2452)
    roots = (29, 30)
    for focus in ((), (29,), (30,), roots):
        restrict = tuple(root for root in roots if root not in focus)
        label = 'frontier_' + (''.join(str(root-28) for root in focus) or 'none')
        assert solve(model, 665, 6, label, focus=focus, restrict=restrict,
                     minimize_copies=True) == 665


if __name__ == '__main__':
    main()
