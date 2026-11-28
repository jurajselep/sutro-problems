"""Integral endpoint tie-breaks on the priced route menu."""
from collections import Counter

from budget_master import enumerate_routes, solve
from crossings import guides
from handoff import lp_prices, read_overlap
from search_scipy import Model, W, dyadic_bound
from semantic_scout import Trace


def main():
    trace = Trace(W/'control.ir')
    seed = W/'repack_arithmetic.ir'
    seed.write_text(trace.emit(trace.order,trace.ops))
    for late_slots in (2,3,4):
        model = Model(seed,Counter({i:(late_slots if i>=52 else 1) for i in range(113)}))
        warm = max((g.warm(model,trace.order) for g in guides()),
                   key=lambda p:dyadic_bound(model,p,3)[0])
        dual,bound,iterations,_ = lp_prices(model,warm,3,665,60)
        _,ready,truncated = enumerate_routes(model,dual,3,665,3000)
        print('menu',late_slots,bound,iterations,len(model.columns),truncated,ready,flush=True)
        if ready:
            solve(model,665,7,f'repack_{late_slots}_fewest',minimize_copies=True)
            solve(model,665,7,f'repack_{late_slots}_mostforks',diversify=True)
            solve(model,665,7,f'repack_{late_slots}_threeB',focus=(28,29,30),diversify=True)


if __name__=='__main__':
    main()
