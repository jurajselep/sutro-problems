"""Retiming by connected dependence closures around a live partial sum."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import sys
import time

W = Path(__file__).resolve().parent
S = W.parents[2]
sys.path[:0] = [str(S.parent), str(S / 'attempts/attempt_0075_ub_outer_tempering_incumbent_tempering/work')]
import exact_alloc as ea

base, _ = ea.parse_ir_to_ssa((W/'control.ir').read_text())
ops = base.ops
n = len(ops)
identity = tuple(range(n))
sem = ea.decompile_semantics(base)
producer = {op.dest: i for i, op in enumerate(ops)}
deps = [tuple(producer[v] for v in op.srcs if v in producer) for op in ops]
users = [[] for _ in ops]
for i, ds in enumerate(deps):
    for d in ds:
        users[d].append(i)
partials = [i for i, op in enumerate(ops) if op.code == 'add' and users[i]]
ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1, n+33))

def allocate(order, wide=False, time_limit=1):
    trace = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order], base.outputs))
    tiers = (ea.extract_liveness_and_cliques(trace)[-1]+2)//2 if wide else 7
    allocation, score, exact = ea.solve_tier_exact(trace, max_tier=tiers, time_limit=time_limit)
    ir = ea.emit_ir_from_ssa(trace, allocation) if allocation and exact else None
    if ir:
        assert ea.verify_and_score_ir(ir) == score
    return score, exact, ir

def moves(order, rng, width, minspan=5):
    pos = {i: j for j, i in enumerate(order)}
    seen = set()
    for p in partials:
        q, = users[p]
        start, stop = pos[p], pos[q]
        if stop-start < minspan:
            continue
        for early in (True, False):
            root, links = (q, deps) if early else (p, users)
            for cut in range(start+1, stop):
                region = {root}
                stack = [root]
                while stack:
                    for j in links[stack.pop()]:
                        if j not in region and ((pos[j] >= cut) if early else (pos[j] < cut)):
                            region.add(j)
                            stack.append(j)
                if not 2 <= len(region) <= width:
                    continue
                if early:
                    boundary = {v for j in region for v in ops[j].srcs if producer.get(v) not in region}
                else:
                    boundary = {ops[j].dest for j in region if any(t not in region for t in users[j]) or ops[j].dest in base.outputs}
                if len(boundary) > 7:
                    continue
                pre = [i for i in order[:cut] if i not in region]
                body = sorted(region, key=pos.__getitem__)
                post = [i for i in order[cut:] if i not in region]
                proposal = tuple(pre+body+post)
                if proposal == order or proposal in seen:
                    continue
                seen.add(proposal)
                after = {i: j for j, i in enumerate(proposal)}
                gain = stop-start-(after[q]-after[p])
                if gain <= 0:
                    continue
                detail = dict(partial=p, consumer=q, span=[stop-start, after[q]-after[p]], cut=cut,
                              direction='advance' if early else 'delay', boundary=sorted(boundary),
                              region=body)
                yield (len(boundary), -gain, rng.random()), proposal, detail

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--prefix', default='probe')
    ap.add_argument('--seconds', type=int, default=20)
    ap.add_argument('--limit', type=int, default=0)
    ap.add_argument('--width', type=int, default=12)
    ap.add_argument('--anchor', type=Path, action='append', default=[])
    ap.add_argument('--minspan', type=int, default=5)
    args = ap.parse_args()
    deadline = time.monotonic() + args.seconds
    rng = random.Random(121)
    best = (10**9, 0)
    counts = Counter()
    anchors = [tuple(json.loads(a.read_text())['order']) for a in args.anchor] or [identity]
    traces = sorted(item for anchor in anchors for item in moves(anchor, rng, args.width, args.minspan))
    print('generated',len(traces),flush=True)
    scored = set()
    with (W/f'{args.prefix}_scores.jsonl').open('w') as log:
        for _, order, detail in traces:
            if time.monotonic() >= deadline or (args.limit and len(scored)>=args.limit):
                break
            if order in scored:
                continue
            scored.add(order)
            score, exact, ir = allocate(order)
            counts[score if exact else 'unresolved'] += 1
            record = dict(score=score, exact=exact, order=order, **detail)
            log.write(json.dumps(record)+'\n')
            if ir and (score, detail['span'][1]-detail['span'][0]) < best:
                best = score, detail['span'][1]-detail['span'][0]
                (W/f'{args.prefix}_best.ir').write_text(ir)
                (W/f'{args.prefix}_best.json').write_text(json.dumps(record))
                print('best',score,detail,flush=True)
    print('counts',dict(counts),flush=True)

if __name__ == '__main__':
    main()
