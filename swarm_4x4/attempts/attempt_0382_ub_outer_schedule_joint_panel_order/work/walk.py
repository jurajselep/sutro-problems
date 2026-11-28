"""Compose fixed-boundary Pareto DP moves by re-anchoring on exact ties."""
import argparse
from collections import Counter
import random
import time

from frontier import WORK, Window, ea, frontier_dp, bits


def run(args):
    rng = random.Random(args.seed)
    text = args.anchor.read_text()
    text_best = text
    pg, addrs = ea.parse_ir_to_ssa(text)
    _, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    best = sum(e-b for b,e in zip(birth,end))
    initial = best
    counts = Counter()
    clock = time.monotonic()
    for step in range(args.steps):
        if time.monotonic()-clock > args.seconds:
            break
        if step % 18 == 0:
            text = text_best
        pg, addrs = ea.parse_ir_to_ssa(text)
        _, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
        tiers = [ea.addr_cost(addrs[v]) for v in range(len(reads))]
        current = sum(e-b for b,e in zip(birth,end))
        width = rng.randint(14, 28)
        m = len(pg.ops)
        left = rng.randrange(m-width+1)
        right = left+width
        win = Window(pg, left, right)
        if rng.randrange(3):
            values = list(set(bits(win.initial)) | set(win.dest))
            for v in rng.sample(values, rng.randint(1, 9)):
                tiers[v] = min(7,max(1,tiers[v]+rng.choice([-1,1])))
        choices, states, clipped = frontier_dp(win, tiers, rng, args.beam, args.labels)
        counts['windows'] += 1
        counts['states'] += states
        counts['clipped'] += clipped
        for _, order in choices:
            if all(i==v for i,v in enumerate(order)):
                continue
            candidate = win.reorder(order)
            alloc, cost, exact = ea.solve_tier_exact(candidate, cutoff=666, max_tier=7, time_limit=0.7)
            if alloc is None:
                counts['no_witness' if cost != 10**9 else 'unresolved'] += 1
                continue
            ir = ea.emit_ir_from_ssa(candidate, alloc)
            assert ea.verify_and_score_ir(ir) == cost
            b, e = ea.extract_liveness_and_cliques(candidate)[1:3]
            span = sum(y-x for x,y in zip(b,e))
            counts['ties' if cost == 665 else 'improvements'] += 1
            if cost < 665 or span < best:
                best = span
                text_best = ir
                args.output.write_text(ir)
                print('best', step, cost, span, left, right, order, flush=True)
            if cost < 665:
                print('summary', initial, best, dict(counts), flush=True)
                return
            if span <= current or rng.randrange(8) == 0:
                text = ir
                break
        if step % 20 == 19:
            print('progress', step+1, best, dict(counts), flush=True)
    print('summary', initial, best, dict(counts), flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--anchor', type=type(WORK), default=WORK/'control.ir')
    p.add_argument('--output', type=type(WORK), default=WORK/'walk.ir')
    p.add_argument('--seed', type=int, default=382)
    p.add_argument('--steps', type=int, default=200)
    p.add_argument('--seconds', type=int, default=120)
    p.add_argument('--beam', type=int, default=300)
    p.add_argument('--labels', type=int, default=6)
    run(p.parse_args())
