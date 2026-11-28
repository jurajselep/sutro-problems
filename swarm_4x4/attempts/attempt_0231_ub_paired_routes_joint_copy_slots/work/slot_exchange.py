"""Find a shorter merge with an explicitly occupied released address-one cut."""
import argparse
from collections import Counter
import time
import numpy as np

from pair_window import WORK, ea, graph, menu, CutPrices, SCALE
from coalesce import pairs, rewrite
from compact import orders
from exchange import insert


def window(base, prior, p, a, b):
    """Align the freed slot by the last arithmetic result before the capture."""
    before = ea.decompile_semantics(base)
    after = ea.decompile_semantics(p)
    old = min((a, b), key=prior.__getitem__)
    if prior[old] != 1:
        return ()
    previous = next(op for op in reversed(base.ops[:old-32]) if op.code != 'copy')
    signatures = [op.dest - 31 for op in p.ops
                  if op.code == previous.code and after[op.dest] == before[previous.dest]]
    if len(signatures) != 1:
        return ()
    lo, = signatures
    return tuple(range(lo, next(j for j in range(lo, len(p.ops)) if p.ops[j].code != 'copy') + 1))


def audit(base, input_addr, candidate, assignment, a, b):
    roots, old_uses = graph(base)
    new_roots, new_uses = graph(candidate)
    _, b0, e0, _, _, _ = ea.extract_liveness_and_cliques(base)
    _, b1, e1, _, _, _ = ea.extract_liveness_and_cliques(candidate)
    root = roots[a]
    op_count = len(old_uses[a]) + len(old_uses[b]) - int((b,0) in old_uses[a])
    merged = [op.dest for op in candidate.ops if op.code == 'copy' and new_roots[op.dest] == root
              and len(new_uses[op.dest]) == op_count]
    if len(merged) != 1:
        return
    merged, = merged
    shrinking = max(e0[a] - b0[a], e0[b] - b0[b]) - (e1[merged] - b1[merged])
    if shrinking <= 0:
        return
    occupant = []
    cuts = window(base,input_addr,candidate,a,b)
    for v, addr in assignment.items():
        if addr != 1 or v < 32 or new_roots[v] == root or candidate.ops[v-32].code != 'copy':
            continue
        if any(b1[v] <= cut < e1[v] for cut in cuts):
            occupant.append((v,new_roots[v],b1[v],e1[v]))
    if occupant:
        return shrinking, (b0[a],e0[a],b0[b],e0[b]), (b1[merged],e1[merged]), cuts, occupant


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seeds', nargs='+')
    ap.add_argument('--seconds', type=float, default=100)
    ap.add_argument('--insert', action='store_true')
    ap.add_argument('--root', type=int, action='append')
    ap.add_argument('--label', default='slot')
    args = ap.parse_args()
    deadline = time.monotonic() + args.seconds
    counts = Counter()
    seen = set()
    best = 665
    best_shrink = 0
    for name in args.seeds:
        seed = (WORK/f'{name}.ir').read_text()
        assert ea.verify_and_score_ir(seed) == 665
        base, prior = ea.parse_ir_to_ssa(seed)
        roots, users = graph(base)
        for a,b in pairs(base):
            if time.monotonic() >= deadline:
                break
            if roots[a] >= 32 or (args.root and roots[a] not in args.root):
                continue
            use = [v for v, _ in users[a] + users[b] if v not in (a,b)]
            for desc, order in orders(base,a,b,a-4,b+10):
                if time.monotonic() >= deadline:
                    break
                if args.insert and desc[0] == 'relocate' and desc[1] not in use:
                    continue
                indexes = {v:i for i,v in enumerate(order)}
                first = min(indexes[v] for v in use)
                p = rewrite(base,a,b,first,roots[a],order)
                if p is None:
                    continue
                key = name, a, b, tuple(p.ops)
                if key in seen:
                    continue
                seen.add(key)
                addr, score, exact = ea.solve_tier_exact(p, cutoff=(666 if not args.insert else 668), max_tier=8)
                counts['merge', bool(addr), score] += 1
                if addr is None:
                    continue
                cuts = window(base,prior,p,a,b)
                if not cuts:
                    continue
                description = name, a, b, roots[a], desc, first
                def consider(program, layout, cost, optimal, edit):
                    nonlocal best, best_shrink
                    detail = audit(base,prior,program,layout,a,b)
                    if detail is None or cost > best:
                        return
                    counts['verified exchange', cost] += 1
                    if cost < best or detail[0] > best_shrink:
                        ir = ea.emit_ir_from_ssa(program,layout)
                        assert ea.verify_and_score_ir(ir) == cost
                        (WORK/f'{args.label}.ir').write_text(ir)
                        best, best_shrink = cost, detail[0]
                        print('witness', description, edit, detail, cost, optimal, flush=True)
                if not args.insert:
                    consider(p,addr,score,exact,'allocation only')
                    continue
                prices = CutPrices(p,addr)
                groups = menu(p,prices,roots[a],min(cuts),max(cuts),3,False)
                for group in groups.values():
                    for capture, delta in group:
                        if time.monotonic() >= deadline:
                            break
                        counts['insert menus'] += 1
                        if capture.gap > max(cuts) or capture.end <= min(cuts):
                            continue
                        if max(delta + np.repeat(prices.offsets, 2)) > best * SCALE:
                            continue
                        q = insert(p,capture.value,capture.gap,capture.consumers)
                        assert q is not None
                        layout, cost, optimal = ea.solve_tier_exact(q,cutoff=best+1,max_tier=8)
                        counts['insert LP',bool(layout),cost] += 1
                        if layout is not None:
                            consider(q,layout,cost,optimal,capture)
            print('pair',name,roots[a],len(seen),dict(counts),flush=True)
    print('summary',len(seen),best,best_shrink,dict(counts),flush=True)


if __name__ == '__main__':
    main()
