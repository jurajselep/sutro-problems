"""Move two reduction packets through a cut they share via a staged input."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations
import json
from pathlib import Path
import random
import sys

W = Path(__file__).resolve().parent
S = W.parents[2]
sys.path[:0] = [str(S.parent), str(next((S/'attempts').glob('attempt_0075*'))/'work')]
import exact_alloc as ea

base, _ = ea.parse_ir_to_ssa((W/'control.ir').read_text())
ops = base.ops
N = len(ops)
identity = tuple(range(N))
producer = {op.dest:i for i, op in enumerate(ops)}
deps = [set(producer[v] for v in op.srcs if v in producer) for op in ops]
users = defaultdict(list)
for i, op in enumerate(ops):
    for v in op.srcs:
        users[v].append(i)
sem = ea.decompile_semantics(base)
partials = [(i, users[op.dest][0]) for i, op in enumerate(ops)
            if op.code == 'add' and users[op.dest]]
ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1, N+33))

def allocate(order, wide=False):
    trace = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order], base.outputs))
    peak = ea.extract_liveness_and_cliques(trace)[-1]
    tiers = (peak+2)//2 if wide else 7
    allocation, score, exact = ea.solve_tier_exact(trace, max_tier=tiers, time_limit=1)
    if allocation and exact:
        ir = ea.emit_ir_from_ssa(trace, allocation)
        assert ea.verify_and_score_ir(ir) == score
        return score, ir
    return None, None

def packets(order, direction="advance"):
    pos = {g:i for i,g in enumerate(order)}
    for s, g in enumerate(ops):
        if g.code != 'copy':
            continue
        muls = [m for m in users[g.dest] if ops[m].code == 'mul' and users[ops[m].dest]]
        for a,b in combinations(muls,2):
            region = {a,b}
            for m in (a,b):
                region.update(users[ops[m].dest])
            if direction == "advance":
                target = [(p,q) for p,q in partials if q in region and p not in region]
            else:
                target = [(p,q) for p,q in partials if p in region and q not in region]
            if not target:
                continue
            boundary = {v for j in region for v in ops[j].srcs if producer.get(v) not in region}
            if len(boundary) > 6:
                continue
            first, last = min(pos[j] for j in region), max(pos[j] for j in region)
            yield s, region, target, sorted(boundary), first, last

def serial_packets(order):
    """Move the production and consumption ends of one partial together."""
    pos = {g:i for i,g in enumerate(order)}
    for p,q in partials:
        if pos[q]-pos[p]<12:
            continue
        region={p,q}
        for a in (p,q):
            region.update(d for d in deps[a] if ops[d].code=='mul')
        boundary = {v for j in region for v in ops[j].srcs if producer.get(v) not in region}
        if len(boundary)<=6 and len(region)>=3:
            yield None,region,[(p,q)],sorted(boundary),min(pos[g] for g in region),max(pos[g] for g in region)

def assess(trial, pos, target, region):
    newpos = {g:i for i,g in enumerate(trial)}
    if any(newpos[d] >= newpos[g] for g in region for d in deps[g]):
        return None
    if any(newpos[g] >= newpos[u] for g in region for u in users[ops[g].dest]):
        return None
    spans = [(pos[q]-pos[p],newpos[q]-newpos[p]) for p,q in target]
    gain = sum(a-b for a,b in spans)
    return (gain, spans) if gain>0 else None

def moves(order, mode, rng, direction):
    pos = {g:i for i,g in enumerate(order)}
    seen = {order}
    cases = serial_packets(order) if direction=="meet" else packets(order, direction)
    for s, region, target, boundary, first, last in cases:
        stable = tuple(g for g in order if g not in region)
        # Cut coordinates are offsets into the fixed background chain.
        before, after = (8,4) if direction=="advance" else (4,20)
        cuts = [i for i,g in enumerate(stable) if first-before <= pos[g] <= last+after]
        for body in permutations(sorted(region)):
            for lo in cuts:
                for hi in ([lo] if mode=='block' else cuts):
                    if hi<lo or (mode=='split' and not 1<=hi-lo<=10):
                        continue
                    trial = stable[:lo]+body[:2]+stable[lo:hi]+body[2:]+stable[hi:]
                    if trial in seen:
                        continue
                    seen.add(trial)
                    result = assess(trial, pos, target, region)
                    if result:
                        gain, spans = result
                        distance = sum(abs(trial.index(g)-pos[g]) for g in region)
                        detail = dict(shared=s, shared_tag=sem[ops[s].dest] if s is not None else None, region=body,
                                      target=target, target_tags=[sem[ops[p].dest] for p,q in target],
                                      spans=spans, gain=gain, cuts=[lo,hi], boundary=boundary,
                                      separator=[(v,sem[v]) for v in boundary])
                        yield (distance-gain, -gain, rng.random()), trial, detail

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('mode', choices=['block','split'])
    ap.add_argument('--direction', choices=['advance','delay','meet'], default='advance')
    ap.add_argument('--limit', type=int, default=100)
    ap.add_argument('--anchor', type=Path)
    ap.add_argument('--name', default='probe')
    args = ap.parse_args()
    order = tuple(json.loads(args.anchor.read_text())['order']) if args.anchor else identity
    print('control', allocate(order)[0], flush=True)
    entries = sorted(moves(order, args.mode, random.Random(230), args.direction))
    print('generated', len(entries), flush=True)
    counts = Counter()
    best = (float('inf'), 0)
    with (W/f'{args.name}.jsonl').open('w',buffering=1) as log:
        for _, trial, detail in entries[:args.limit]:
            score, ir = allocate(trial)
            counts[score] += 1
            row = dict(detail, score=score, order=trial)
            log.write(json.dumps(row)+'\n')
            if ir and (score,-detail['gain']) < best:
                best = score,-detail['gain']
                (W/f'{args.name}.ir').write_text(ir)
                (W/f'{args.name}.json').write_text(json.dumps(row))
                print('best',score,detail,flush=True)
    print('counts',sorted(counts.items(), key=str),flush=True)

if __name__ == '__main__':
    main()
