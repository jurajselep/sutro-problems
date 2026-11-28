"""Probe the exact direct handoff with the previously verified 665 shape as a hint."""
import numpy as np

from budget_master import enumerate_routes
from integral import select
from handoff import Handoff, demands, lp_prices, read_overlap
from search_scipy import A, Model, dyadic_bound, previous_dual
from semantic_scout import Trace, shape


def main():
    seed = next(A.glob('attempt_0313*/candidate/best_4x4.ir'))
    trace = Trace(seed)
    narrow = shape(seed)
    model = Model(seed,narrow)
    handoff = Handoff(('C',15,4),('C',15,7),('B',3,3))
    demands(model,trace,trace.order,(handoff,),'first')
    baseline = model.baseline
    assert np.all((baseline&model.need)==model.need)
    assert not np.any(baseline&model.ban)
    model.add_paths(baseline)
    prices, bound, _, _ = lp_prices(model,previous_dual(model),3,665,70)
    num, ready, trunc = enumerate_routes(model,prices,3,665,4500)
    print('calibration', bound, num, ready, trunc, len(model.columns),flush=True)
    assert ready
    for width in (3,7):
        numerator, scale = dyadic_bound(model,prices,width)
        print(f'exact calibration width={width} bound={numerator}/{scale}',flush=True)
    for root in (11,15):
        def accepts(r,path):
            return r not in (31,root) or read_overlap(model,r,path)
        select(model,665,f'calibrate_hs{root}',admissible=accepts,seconds=22)


if __name__ == '__main__':
    main()
