"""Search paired capture edits on the proven shortened-copy exchange."""
import argparse
from collections import Counter
import time

from pair_window import WORK, ea, valid, menu, repartitions, feasible_pairs, insert_pair, CutPrices
from slot_exchange import audit, window


def neighbors(program):
    yield None, program
    ops = program.ops
    for old in range(84, 100):
        if ops[old].code == 'copy':
            continue
        for new in range(max(83, old-4), min(101, old+5)):
            if new == old:
                continue
            order = list(ops)
            op = order.pop(old)
            order.insert(new, op)
            q = valid(order, program.outputs)
            if q is not None:
                yield (old, new), q


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds', type=float, default=100)
    ap.add_argument('--cap', type=int, default=664)
    ap.add_argument('--mode', choices=('retime', 'partition'), default='partition')
    ap.add_argument('--per-order', type=int)
    ap.add_argument('--skip-fixed', action='store_true')
    args = ap.parse_args()
    deadline = time.monotonic() + args.seconds
    base, prior = ea.parse_ir_to_ssa((WORK/'sixfork_actual.ir').read_text())
    p, _ = ea.parse_ir_to_ssa((WORK/'slot_first.ir').read_text())
    counts = Counter()
    seen = set()
    for move, q in neighbors(p):
        if time.monotonic() >= deadline:
            break
        if move is None and args.skip_fixed:
            continue
        counts['orders'] += 1
        cuts = window(base, prior, q, 118, 119)
        if not cuts:
            continue
        addr, score, opt = ea.solve_tier_exact(q,cutoff=668,max_tier=8)
        counts['baseline', score, bool(addr)] += 1
        if addr is None:
            continue
        lo, hi = min(cuts), max(cuts)
        price = CutPrices(q, addr)
        groups = menu(q, price, 7, lo, hi, 6, True)
        use_partition = args.mode == 'partition'
        if use_partition:
            for root, edits in repartitions(q, price, 7, lo, hi, 6).items():
                groups[root].extend(edits)
        counts['priced orders'] += 1
        pairs = list(feasible_pairs(groups, price, lo, hi, args.cap, counts, True, use_partition))
        pairs.sort(key=lambda row: row[0])
        counts['survivors'] += len(pairs)
        for bound, a, b in pairs[:args.per_order]:
            if time.monotonic() >= deadline:
                break
            routed, inserted = insert_pair(q, a, b)
            key = tuple(routed.ops)
            if key in seen:
                continue
            seen.add(key)
            ad, cost, optimal = ea.solve_tier_exact(routed,cutoff=args.cap+1,max_tier=8)
            counts['scored',cost,bool(ad)] += 1
            if ad is None:
                continue
            aligned = audit(base,prior,routed,ad,118,119)
            ir = ea.emit_ir_from_ssa(routed,ad)
            assert ea.verify_and_score_ir(ir) == cost
            print('witness', move, a, b, cost, optimal, aligned, flush=True)
            (WORK/f'focus_{args.mode}_{cost}.ir').write_text(ir)
            if cost < 665:
                return
        if counts['priced orders'] % 5 == 0:
            print('progress', move, len(seen), dict(counts), flush=True)
    print('summary',len(seen),dict(counts),flush=True)


if __name__ == '__main__':
    main()
