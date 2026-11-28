"""Ablate each neighboring input fork while pinning both late B captures."""
from collections import Counter
import numpy as np

from budget_master import enumerate_routes, solve
from search_scipy import Model, W
from semantic_scout import shape


def main():
    seed = W/'probe_seed.ir'
    old=next(W.parent.parent.glob('attempt_0255*/work'))
    m=Model(seed,shape(seed))
    bound, ready, trunc=enumerate_routes(m,np.load(old/'tie_pairs_000_dual.npy'),3,665,3500)
    assert (bound,ready,trunc,len(m.columns))==(697303040,True,0,2452)
    counts=Counter(root for root,path in m.columns if root<32 and any(k.bit_count()>1 for k in path))
    print('forkable inputs',sorted(counts.items()),flush=True)
    for root in counts:
        if root in (7,29,30):
            continue
        solve(m,665,8,f'third_{root}',focus=(29,30,root),minimize_copies=True)


if __name__=='__main__':
    main()
