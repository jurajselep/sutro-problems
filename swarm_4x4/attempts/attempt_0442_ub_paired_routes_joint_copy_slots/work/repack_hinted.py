"""Integral endpoint tie-breaks on the priced route menu."""
from collections import Counter

from budget_master import enumerate_routes, solve
from crossings import guides
from handoff import lp_prices
from search_scipy import Model, W, dyadic_bound, ea
from semantic_scout import Trace


def main():
    trace = Trace(W/'control.ir')
    seed = W/'control.ir'
    program, _ = ea.parse_ir_to_ssa(seed.read_text())
    for late_slots in (2,3):
        slots = Counter()
        gap = copies = 0
        for i, op in enumerate(program.ops):
            if op.code == 'copy':
                copies += 1
                continue
            slots[i] = max(0,(late_slots if gap>=52 else 1)-copies)
            gap += 1
            copies = 0
        slots[len(program.ops)] = late_slots
        model = Model(seed,slots)
        model.add_paths(model.baseline)
        warm = max((g.warm(model,trace.order) for g in guides()),
                   key=lambda p:dyadic_bound(model,p,3)[0])
        dual,bound,iterations,_ = lp_prices(model,warm,3,665,60)
        _,ready,truncated = enumerate_routes(model,dual,3,665,3000)
        print('menu',late_slots,bound,iterations,len(model.columns),truncated,ready,flush=True)
        if ready:
            solve(model,665,7,f'hinted_{late_slots}_fewest',minimize_copies=True,warm_start=True)
            solve(model,665,7,f'hinted_{late_slots}_mostforks',diversify=True,warm_start=True)
            solve(model,665,7,f'hinted_{late_slots}_threeB',focus=(28,29,30),diversify=True,warm_start=True)


if __name__=='__main__':
    main()
