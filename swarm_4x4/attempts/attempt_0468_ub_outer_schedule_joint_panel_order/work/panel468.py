"""Stable single-boundary pulls from the dispatch DAG, with full trace coloring."""
from collections import Counter, defaultdict
from pathlib import Path
import sys

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
sys.path[:0] = [str(ROOT.parent), str(next(ROOT.glob('attempts/attempt_0075*/work')))]
import exact_alloc as ea

base, _ = ea.parse_ir_to_ssa((W / 'control.ir').read_text())
ops = base.ops
tag = ea.decompile_semantics(base)
sources = {o.dest: i for i, o in enumerate(ops)}
deps = [{sources[s] for s in o.srcs if s in sources} for o in ops]
identity = tuple(range(len(ops)))
lines = defaultdict(list)
product = {}
for i, o in enumerate(ops):
    if o.code == 'mul':
        a, b = sorted(tag[s] for s in o.srcs)
        product[i] = (a[1], b[2], a[2])
    for label in {tag[s] for s in o.srcs}:
        if label[0] in ('A', 'B'):
            lines[label].append(i)
lines = {k: tuple(v) for k, v in lines.items() if sum(i in product for i in v) == 4}

def pull(cut, packet, folds=0):
    picked = set(packet)
    if folds:
        depth = {i: 0 for i in picked}
        for i in range(cut, min(len(ops), max(packet) + 6)):
            via = deps[i] & picked
            if ops[i].code == 'add' and via:
                d = 1 + min(depth[j] for j in via)
                if d <= folds:
                    picked.add(i)
                    depth[i] = d
    for i in reversed(identity[cut:]):
        if i in picked:
            picked.update(j for j in deps[i] if j >= cut)
    return identity[:cut] + tuple(sorted(picked)) + tuple(i for i in identity[cut:] if i not in picked)

def releases(order):
    where = {i: j for j, i in enumerate(order)}
    return [(k, v[-1], new) for k, v in lines.items()
            if (new := max(where[i] for i in v)) < v[-1]]

def recolor(order, seconds=1):
    rank = {i: j for j, i in enumerate(order)}
    assert all(rank[j] < rank[i] for i in order for j in deps[i])
    p = ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order], base.outputs))
    peak = ea.extract_liveness_and_cliques(p)[-1]
    cap = (peak + 2) // 2
    ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1, cap+1))
    address, cost, optimal = ea.solve_tier_exact(p, max_tier=cap, time_limit=seconds)
    ir = ea.emit_ir_from_ssa(p, address) if address else None
    if ir:
        assert ea.verify_and_score_ir(ir) == cost
    return cost, optimal, ir

def scan(name, trials):
    seen = set()
    counts = Counter()
    best = (float('inf'), 0, 0)
    for label, order in trials:
        earlier = releases(order)
        if order in seen or not earlier:
            continue
        seen.add(order)
        cost, optimal, ir = recolor(order)
        counts[cost, optimal] += 1
        print(label, cost, optimal, earlier, flush=True)
        if optimal and ir:
            merit = (cost, -max(old-new for _,old,new in earlier),
                     -sum(old-new for _,old,new in earlier))
            if merit < best:
                best = merit
                (W / f'{name}.ir').write_text(ir)
                (W / f'{name}.order').write_text(' '.join(map(str, order)) + '\n')
                print('BEST', best, label, flush=True)
    print('DONE', len(seen), sorted(counts.items()), flush=True)

def pilot():
    for cut in (128, 127, 126, 125, 124, 123, 121, 119):
        for fold in (0,1):
            yield (cut, 131, fold), pull(cut, (131,), fold)

if __name__ == '__main__':
    scan('pilot', pilot())
