"""Test whether both tier-one captures can advance while preserving useful forks."""
import itertools
import numpy as np

from budget_master import enumerate_routes, solve
from search_scipy import Model, W, tier
from semantic_scout import shape


def main():
    seed = W / 'probe_seed.ir'
    old = next(W.parent.parent.glob('attempt_0255*/work'))
    seed.write_text((old / 'pairs_000_seed.ir').read_text())
    m = Model(seed, shape(seed))
    bound, ready, trunc = enumerate_routes(m, np.load(old/'tie_pairs_000_dual.npy'), 3, 665, 3500)
    assert (bound, ready, trunc, len(m.columns)) == (697303040, True, 0, 2452)
    arithmetic = np.r_[0,np.cumsum([event is not None for event in m.events])]
    uses = {root: np.flatnonzero(m.reads[root]) for root in (29,30)}
    assert [list(arithmetic[uses[r]]) for r in (29,30)] == [[75,79,83,87],[89,93,97,99]]

    def profile(root, path):
        capture = next((k for k,(pre,post) in enumerate(zip(path,path[1:]))
                        if post & ~pre & 1),None)
        if capture is None:
            return None
        return int(arithmetic[capture]), sum(tier(path[t]) == 1 for t in uses[root])

    for a, b, n in itertools.product((74,75),(88,89),(2,1)):
        def accepts(root, path):
            if root == 29:
                return profile(root,path) == (a,1)
            if root == 30:
                return profile(root,path) == (b,n)
            return True
        label=f'capture_{a}_{b}_{n}'
        print('configuration',label,flush=True)
        solve(m,665,10,label,focus=(29,30),minimize_copies=True,admissible=accepts)


if __name__ == '__main__':
    main()
