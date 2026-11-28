"""Swap nearby adjoint products, then replan both routes and their reductions."""
from collections import defaultdict
from heapq import heappop, heappush
from pathlib import Path
import argparse
import random
import time

from adjoint_a import measure
from joint_routes import Trace, optimize
from exact_alloc import (
    SSAProgram, canonicalize_ssa, verify_and_score_ir,
)


def swap_products(trace, a, b):
    ops = trace.program.ops
    pos = {op.dest: i for i, op in enumerate(ops)}
    by_id = {op.dest: op for op in ops}
    rank = pos.copy()
    rank[a], rank[b] = rank[b], rank[a]
    # A capture needed by the advancing product follows it to the earlier cut.
    stack = [a, b]
    while stack:
        value = stack.pop()
        for source in by_id[value].srcs:
            if source >= 32 and rank[source] > rank[value]:
                assert by_id[source].code == 'copy'
                rank[source] = rank[value]
                stack.append(source)
    wait = {}
    readers = defaultdict(list)
    heap = []
    for op in ops:
        deps = set(src for src in op.srcs if src >= 32)
        wait[op.dest] = len(deps)
        for src in deps:
            readers[src].append(op.dest)
        if not deps:
            heappush(heap, (rank[op.dest], pos[op.dest], op.dest))
    ordered = []
    while heap:
        _, _, oid = heappop(heap)
        ordered.append(by_id[oid])
        for reader in readers[oid]:
            wait[reader] -= 1
            if not wait[reader]:
                heappush(heap, (rank[reader], pos[reader], reader))
    assert len(ordered) == len(ops)
    return canonicalize_ssa(SSAProgram(ordered, trace.program.outputs))


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('path', type=Path)
    cli.add_argument('output', type=Path)
    cli.add_argument('--seconds', type=float, default=90)
    cli.add_argument('--seed', type=int, default=228)
    args = cli.parse_args()
    rng = random.Random(args.seed)
    deadline = time.monotonic() + args.seconds
    text = args.path.read_text()
    best = verify_and_score_ir(text)
    args.output.write_text(text)
    stats = defaultdict(int)
    while time.monotonic() < deadline:
        trace = Trace(text)
        products = [op for _,op in trace.math]
        jobs = [(i,j) for i in range(63) for j in range(i+1,min(i+8,64))]
        rng.shuffle(jobs)
        shortlist = []
        gained = False
        for i,j in jobs:
            if time.monotonic() >= deadline:
                break
            a,b = products[i],products[j]
            math = (a,b)
            p = swap_products(trace, a.dest,b.dest)
            score, optimal, ir = measure(p, .25, best+8)
            stats['swap'] += 1
            if ir is None:
                continue
            owners = {trace.origins[s] for op in math for s in op.srcs}
            owners.update(32+trace.owners[op.dest][1] for op in math)
            if score < best:
                best,text,gained = score,ir,True
                args.output.write_text(text)
                print('swap best', best, (i,j), sorted(owners), optimal, flush=True)
                break
            shortlist.append((score,(i,j),frozenset(owners),ir))
        if gained:
            continue
        for score, pair, owners, ir in sorted(shortlist)[:96]:
            if time.monotonic() >= deadline:
                break
            status, lower, witness = optimize(Trace(ir), owners, best-1, 1.1, True)
            stats[status] += 1
            if witness:
                best,text,gained = verify_and_score_ir(witness),witness,True
                args.output.write_text(text)
                print('coupled best', best, pair, sorted(owners), status, lower, flush=True)
                break
        if not gained:
            break
    print('done', best, dict(stats), flush=True)


if __name__ == '__main__':
    main()
