"""Jointly retime a relay's product/add packet and its final capture."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parents[1].glob('attempt_0213*/work'))))
from probe import ea, input_routes, rebuild


def packets(base, root, radius, paired):
    _, _, uses = input_routes(base)
    indices = [i for i, _ in uses[root]]
    consumers = {
        i: next((j for j, op in enumerate(base.ops) if base.ops[i].dest in op.srcs), None)
        for i in indices
    }
    for i in indices:
        j = consumers[i]
        if j is None or base.ops[j].code != 'add':
            continue
        anchors = list(range(max(0, i-radius), min(len(base.ops), i+radius+1)))
        for anchor in anchors:
            block = [i, j]
            if anchor in block:
                continue
            choices = [None]
            if paired:
                choices += [(k, target) for k in indices if k != i and abs(k-i) <= 12
                            for target in (anchor-2, anchor-1, anchor+1, anchor+2)
                            if 0 <= target < len(base.ops) and target not in (i,j,k,anchor)]
            for second in choices:
                removed = block + ([second[0]] if second else [])
                order = []
                for pos in range(len(base.ops)):
                    if pos == anchor:
                        order.extend(block)
                    if second and pos == second[1]:
                        order.append(second[0])
                    if pos not in removed:
                        order.append(pos)
                available = set(range(32))
                for pos in order:
                    op = base.ops[pos]
                    if any(s not in available for s in op.srcs):
                        break
                    available.add(op.dest)
                else:
                    trace = ea.canonicalize_ssa(ea.SSAProgram([base.ops[pos] for pos in order], base.outputs))
                    yield (i,j,anchor,second), trace


def menu(base, root, span, full):
    _, copies, uses = input_routes(base)
    reads = [i for i, _ in uses[root]]
    for part in product(range(3), repeat=4):
        if 1 not in part or part.count(2) < 2:
            continue
        if not full and part not in ((0,1,2,2),(1,1,2,2),(1,2,1,2),(1,2,2,1)):
            continue
        first_relay = min(i for i,k in zip(reads,part) if k==1)
        last_relay = max(i for i,k in zip(reads,part) if k==1)
        first_final = min(i for i,k in zip(reads,part) if k==2)
        if first_relay >= first_final:
            continue
        first_slots = set(range(max(0,first_relay-span),first_relay+1))
        first_slots.update(i for i in copies[root] if i <= first_relay)
        second_slots = set(range(max(first_relay+1,first_final-span),first_final+1))
        second_slots.update(i for i in copies[root] if first_relay < i <= first_final)
        for a,b in product(sorted(first_slots),sorted(second_slots)):
            yield (a,b),part


def main():
    p = argparse.ArgumentParser()
    p.add_argument('source', type=Path)
    p.add_argument('label')
    p.add_argument('--roots', type=int, nargs='+', default=[29])
    p.add_argument('--span', type=int, default=2)
    p.add_argument('--radius', type=int, default=4)
    p.add_argument('--seconds', type=int, default=60)
    p.add_argument('--paired', action='store_true')
    p.add_argument('--full', action='store_true')
    p.add_argument('--cap', type=int, default=665)
    a = p.parse_args()
    import time
    start = time.monotonic()
    base,_ = ea.parse_ir_to_ssa(a.source.read_text())
    rng = random.Random(467)
    cases = [(None, root, base, route) for root in a.roots for route in menu(base,root,a.span,a.full)]
    more = [(move, root, trace, route) for root in a.roots
            for move, trace in packets(base,root,a.radius,a.paired)
            for route in menu(trace,root,a.span,a.full)]
    rng.shuffle(more)
    cases.extend(more)
    print('menu', len(cases),flush=True)
    seen = set()
    totals = Counter()
    best = a.cap
    rank = ()
    for move,root,base,route in cases:
        if time.monotonic()-start > a.seconds:
            break
        trace = rebuild(base,{root:route})
        key = tuple(trace.ops)
        if key in seen:
            continue
        seen.add(key)
        addr, score, exact = ea.solve_tier_exact(trace,max_tier=8,cutoff=best+1,time_limit=.8)
        if not addr:
            totals['excluded' if exact or best < score < 10**9 else 'unresolved'] += 1
            continue
        totals[score,exact] += 1
        _, cc, us = input_routes(trace)
        chain = [root] + [trace.ops[c].dest for c in cc[root]]
        homes = [addr[v] for v in chain]
        tiers = [ea.addr_cost(home) for home in homes]
        joins = []
        for k, (i, _) in zip(route[1],us[root]):
            if k != 1:
                continue
            v=trace.ops[i].dest
            if i+1 < len(trace.ops) and v in trace.ops[i+1].srcs:
                joins.append((i,addr[v],addr[trace.ops[i+1].dest]))
        quality = (len(set(route[1])), len(set(tiers)), bool(move),
                   any(x==y==1 for _,x,y in joins), route[0][1]-route[0][0])
        if exact and (score < best or (score == best and quality > rank)):
            best, rank = score, quality
            ir = ea.emit_ir_from_ssa(trace,addr)
            assert ea.verify_and_score_ir(ir) == score
            (HERE/f'{a.label}.ir').write_text(ir)
            (HERE/f'{a.label}.recipe').write_text(repr((str(a.source), move,root,route,score, homes, joins))+'\n')
            print('witness',score,move,root,route,homes,joins,flush=True)
    print('summary',len(seen),dict(totals),round(time.monotonic()-start,1),flush=True)

if __name__ == '__main__':
    main()
