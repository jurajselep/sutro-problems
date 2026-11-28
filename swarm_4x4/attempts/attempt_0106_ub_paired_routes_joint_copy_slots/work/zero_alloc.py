"""Exactly allocate the control's zero-reduced-cost three-user routes."""
from collections import Counter
from itertools import product
import argparse
import json

from relay import ea, input_routes, trace, HERE


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--broad', action='store_true')
    opts = ap.parse_args()
    label = 'broad' if opts.broad else 'zero'
    program, _ = ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
    roots, copies, uses = input_routes(program)
    gaps = [[] for _ in range(113)]
    g = 0
    for pos, op in enumerate(program.ops):
        gaps[g].append(pos)
        if op.code != 'copy':
            g += 1
    assert g == 112
    gaps[-1].append(len(program.ops))
    pool = json.loads((HERE/f'{label}_routes.json').read_text())
    seen = set()
    counts = Counter()
    original = {}
    for r, moves in enumerate(uses):
        values = [r]+[program.ops[i].dest for i in copies[r]]
        original[r] = [values.index(program.ops[i].srcs[arg]) for i, arg in moves]
    pool.sort(key=lambda route: (route[3] == original[route[0]], route[2]-route[1]))
    for root, g0, g1, part in pool:
        if opts.broad and part == original[root]:
            continue
        for i, j in product(gaps[g0], gaps[g1]):
            routed = trace(program, roots, copies, uses, root, i, j, part)
            key = tuple(routed.ops)
            if key in seen:
                continue
            seen.add(key)
            addr, cost, exact = ea.solve_tier_exact(routed, cutoff=666, time_limit=1)
            counts[('feasible' if addr else 'pruned', cost, exact)] += 1
            if addr:
                _, slots, _ = input_routes(routed)
                addresses = [addr[root]] + [addr[routed.ops[k].dest] for k in slots[root]]
                distinct = len(set(map(ea.addr_cost, addresses))) == 3
                print('witness', root, g0, g1, i, j, part, addresses, cost, exact, distinct, flush=True)
                if distinct:
                    ir = ea.emit_ir_from_ssa(routed, addr)
                    assert ea.verify_and_score_ir(ir) == cost
                    (HERE/f'{label}_665.ir').write_text(ir)
    print('distinct traces', len(seen), dict(counts), flush=True)


if __name__ == '__main__':
    main()
