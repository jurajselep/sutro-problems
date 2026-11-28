"""Exact placement of integer row and column shears of a frozen IR."""
import argparse
from collections import defaultdict
from pathlib import Path
import sys

W = Path(__file__).resolve().parent
S = W.parents[2]
sys.path.insert(0, str(next((S / 'attempts').glob('attempt_0075_*/work'))))
import exact_alloc as ea

ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1, 100))


def sheared(base, physical, axis, partner, target, timing, inverse):
    post = len(base.ops)
    birth = {i: -1 for i in range(32)}
    last = {}
    alias = {i: i for i in range(32)}
    first = {}
    for i, op in enumerate(base.ops):
        birth[op.dest] = i
        for value in op.srcs:
            last[value] = i
            first.setdefault(value, i)
        if op.code == 'copy':
            alias[op.dest] = alias[op.srcs[0]]

    if axis == 'row':
        inputs = [(4*partner+k, 4*target+k) for k in range(4)]
        outputs = [(4*partner+j, 4*target+j) for j in range(4)]
    else:
        inputs = [(16+4*k+partner, 16+4*k+target) for k in range(4)]
        outputs = [(4*i+partner, 4*i+target) for i in range(4)]

    insert = defaultdict(list)
    replacement = {}
    dest = 32 + post
    for anchor, original in inputs:
        cut = first[original]
        options = [v for v in alias if alias[v] == anchor and birth[v] < cut]
        if timing == 'latest':
            source = min(options, key=lambda v: (last[v] < cut, -last[v], ea.addr_cost(physical[v])))
        else:
            source = min(options, key=lambda v: (last[v] < cut, ea.addr_cost(physical[v]), -last[v]))
        if timing == 'overlap':
            cut = min(cut, last[source])
        insert[cut].append(ea.SSAOp('sub', dest, (original, source)))
        replacement[original] = dest
        dest += 1

    exits = list(base.outputs)
    for p, q in outputs:
        a, b = base.outputs[p], base.outputs[q]
        cut = max(birth[a], birth[b]) + 1 if inverse == 'early' else post
        insert[cut].append(ea.SSAOp('add', dest, (a, b)))
        exits[q] = dest
        dest += 1

    operations = []
    for i, op in enumerate(base.ops):
        operations.extend(insert[i])
        operations.append(ea.SSAOp(op.code, op.dest, tuple(replacement.get(v, v) for v in op.srcs)))
    operations.extend(insert[post])
    return ea.canonicalize_ssa(ea.SSAProgram(operations, tuple(exits)))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--anchor', type=Path, default=W/'control.ir')
    parser.add_argument('--wide', action='store_true')
    parser.add_argument('--label', default='probe')
    args = parser.parse_args()
    raw = args.anchor.read_text()
    base, physical = ea.parse_ir_to_ssa(raw)
    print('control', ea.verify_and_score_ir(raw), flush=True)
    seen = set()
    best = float('inf')
    for axis in ('row', 'col'):
        for partner in range(4):
            for target in range(4):
                if partner == target or not args.wide and abs(partner-target) != 1:
                    continue
                timings = ('cheap', 'latest', 'overlap') if args.wide else ('cheap',)
                inverses = ('early', 'exit') if args.wide else ('early',)
                for timing in timings:
                    for inverse in inverses:
                        trace = sheared(base, physical, axis, partner, target, timing, inverse)
                        key = (tuple(trace.ops), trace.outputs)
                        if key in seen:
                            continue
                        seen.add(key)
                        peak = ea.extract_liveness_and_cliques(trace)[-1]
                        # Tier t can absorb all >=t allocations when 2t-1 >= peak.
                        tiers = (peak+2)//2
                        allocation, score, exact = ea.solve_tier_exact(trace, max_tier=tiers, time_limit=3)
                        info = (axis, partner, target, timing, inverse, peak, score, exact)
                        if allocation:
                            ir = ea.emit_ir_from_ssa(trace, allocation)
                            assert ea.verify_and_score_ir(ir) == score, info
                            if score < best:
                                best = score
                                (W/f'{args.label}_best.ir').write_text(ir)
                                print('best', *info, flush=True)
                        print('trace', *info, flush=True)
    print('summary', len(seen), best, flush=True)


if __name__ == '__main__':
    main()
