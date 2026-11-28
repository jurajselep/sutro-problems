"""Exhaust adjacent, single-operation and consumer-block compacting moves."""
from coalesce import *
import argparse
import hashlib
import json
import time


def orders(p, a, b, left, right):
    root, users = graph(p)
    base = [op.dest for op in p.ops]
    yield ('same',), base
    consumers = [v for v, _ in users[a] + users[b] if v not in (a, b)]
    for v in sorted({v for v in base if left <= v < right} | set(consumers)):
        for j in range(max(0, v - 32 - 12), min(len(base), v - 32 + 13)):
            if abs(j - (v - 32)) < 1:
                continue
            order = base[:]
            order.pop(v - 32)
            order.insert(j, v)
            yield ('relocate', v, j), order
    sem = ea.decompile_semantics(p)
    for v in consumers:
        tag = sem[v]
        if tag[0] != 'C':
            continue
        group = [op.dest for op in p.ops[v-32:] if sem[op.dest][:2] == tag[:2]]
        for width in range(2, len(group) + 1):
            block = group[:width]
            rest = [w for w in base if w not in block]
            for i in range(max(0,v-32-20), min(len(rest)+1, v-32+21)):
                yield ('block', tuple(block), i), rest[:i]+block+rest[i:]


def order_proposals(p, span):
    for a, b in pairs(p):
        root, users = graph(p)
        for desc, order in orders(p, a, b, a-6, max(a+16,b+10)):
            indexes = {v:i for i,v in enumerate(order)}
            source = root[a]
            first = min(indexes[v] for v, _ in users[a] + users[b] if v not in (a, b))
            for gap in range(max(0, first-span), first+1):
                new = rewrite(p, a, b, gap, source, order)
                if new:
                    yield (a,b,gap,desc), new


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('names', nargs='+')
    parser.add_argument('--span', type=int, default=2)
    parser.add_argument('--seconds', type=float, default=165)
    opts = parser.parse_args()
    seen = set()
    counts = Counter()
    start = time.monotonic()
    for name in opts.names:
        source = (HERE/f'{name}.ir').read_text()
        assert ea.verify_and_score_ir(source) == 665
        p, _ = ea.parse_ir_to_ssa(source)
        ct = Counter()
        for move, new in order_proposals(p, opts.span):
            if time.monotonic() - start > opts.seconds:
                print('time limit', flush=True)
                break
            key = tuple(new.ops)
            if key in seen:
                ct['duplicate'] += 1
                continue
            seen.add(key)
            score, ir, exact = check(new, 666)
            ct['exact score' if exact else 'bound/status',score, bool(ir)] += 1
            if ir:
                sig = hashlib.sha256(ir.encode()).hexdigest()[:10]
                print('witness', name, score, move, sig, flush=True)
                (HERE/f'compact_{score}_{sig}.ir').write_text(ir)
                if score < 665:
                    return
        counts.update(ct)
        print(name, 'summary', dict(ct), 'elapsed',round(time.monotonic()-start,1),flush=True)
    print('total', dict(counts), flush=True)

if __name__ == '__main__':
    main()
