"""DP over a bounded order window, with an optional ordered spine and tier domains."""
import argparse
from collections import Counter
from pathlib import Path
import random
import subprocess
import sys

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[3]
sys.path[:0] = [str(ROOT), str(next((ROOT / 'swarm_4x4/attempts').glob('attempt_0075*/work')))]
import exact_alloc as ea


def tier_capacity(n, birth, end, tiers, flexible, gap):
    cap = [2*t-1 for t in range(1,8)]
    for v in range(n):
        if v not in flexible and birth[v] <= gap < end[v]:
            cap[tiers[v]-1] -= 1
    return cap


def prefix_labels(n, birth, end, tiers, left, flexible, slots, domains, reads, cutoff):
    changing = sorted(v for v in flexible if birth[v] <= left)
    cap = [tier_capacity(n,birth,end,tiers,flexible,g) for g in range(left+1)]
    result = []
    reference = sum((tiers[v]-min(domains[v]))*reads[v] for v in changing)

    def visit(index, cost, packed):
        if index == len(changing):
            result.append([cost, cost-reference, packed & ((1 << 64)-1), packed >> 64])
            return
        v = changing[index]
        for tier in domains[v]:
            charge = (tier-min(domains[v]))*reads[v]
            if cost+charge > cutoff or any(
                    cap[g][tier-1] <= 0 for g in range(birth[v],left+1)):
                continue
            for g in range(birth[v],left+1):
                cap[g][tier-1] -= 1
            visit(index+1,cost+charge,packed | (tier << (3*slots[v])))
            for g in range(birth[v],left+1):
                cap[g][tier-1] += 1

    visit(0,0,0)
    return result


def query(solver, pg, lifetime, tiers, left, right, flexible, mobile, args):
    n, birth, end, reads, _, _ = lifetime
    incoming = [v for v in range(n) if birth[v] <= left < end[v]]
    ids = incoming + [pg.ops[k].dest for k in range(left, right)]
    local = {v: i for i, v in enumerate(ids)}
    users = Counter()
    for k in range(left, right):
        for src in set(pg.ops[k].srcs):
            users[src] |= 1 << (k-left)
    domains = {
        v: range(max(1, tiers[v]-args.radius), min(7, tiers[v]+args.radius)+1)
        if v in flexible else (tiers[v],)
        for v in ids
    }
    domains.update(args.forced)
    charged = flexible | set(ids[len(incoming):])
    base = sum(reads[v]*tiers[v] for v in charged)
    minimum = sum(reads[v]*min(domains[v]) for v in charged)
    rows = [[right-left, len(incoming), base-minimum+args.slack, args.limit, args.retain]]
    slots = {v: i for i, v in enumerate(sorted(flexible))}
    for v in ids:
        rows.append([tiers[v], reads[v], slots.get(v, -1), max(0,end[v]-right),
                     sum(1 << t for t in domains[v]), users[v], int(v in args.marked)])
    spine = -1
    for k in range(left, right):
        op = pg.ops[k]
        current = k-left
        needs = sum(1 << (birth[v]-left-1) for v in set(op.srcs) if birth[v] > left)
        for before, after in getattr(args, 'extra_edges', ()):
            if k == after:
                if not left <= before < right:
                    raise ValueError('Ordering constraint crosses the fixed exterior')
                needs |= 1 << (before-left)
        if k not in mobile:
            if spine >= 0:
                needs |= 1 << spine
            spine = current
        rows.append([needs, max(0,current-args.band), min(right-left-1,current+args.band),
                     len(op.srcs), *(local[v] for v in op.srcs)])
    rows.append([len(pg.ops)+1-right])
    for gap in range(right, len(pg.ops)+1):
        rows.append(tier_capacity(n,birth,end,tiers,flexible,gap))
    starts = prefix_labels(n,birth,end,tiers,left,flexible,slots,domains,reads,base-minimum+args.slack)
    rows += [[len(starts)], *starts]
    solver.stdin.write(''.join(' '.join(map(str, row))+'\n' for row in rows))
    solver.stdin.flush()
    paths = []
    while line := solver.stdout.readline():
        tag, *fields = line.split()
        fields = list(map(int, fields))
        if tag == 'end':
            return paths, fields
        score, lo, hi, *choices = fields
        packed = (hi << 64) | lo
        positions = list(range(left)) + [left+k for k in choices[::2]] + list(range(right,len(pg.ops)))
        chosen = tiers.copy()
        for v in flexible.intersection(incoming):
            chosen[v] = (packed >> (3*slots[v])) & 7
        for index, tier in zip(choices[::2], choices[1::2], strict=True):
            chosen[pg.ops[left+index].dest] = tier
        paths.append((positions, chosen, minimum+score-base))
    raise RuntimeError('DP exited before completing window')


def replay(pg, order, tiers):
    q = ea.canonicalize_ssa(ea.SSAProgram([pg.ops[k] for k in order],pg.outputs))
    assigned = tiers[:32] + [tiers[pg.ops[k].dest] for k in order]
    n, b, e, reads, _, _ = ea.extract_liveness_and_cliques(q)
    ir = ea.emit_ir_from_ssa(q, ea.color_tiers_fast(n,b,e,reads,assigned))
    return q, ir, ea.verify_and_score_ir(ir)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('seed', type=Path)
    p.add_argument('--windows', required=True, help='Comma-separated left:right operation indices')
    p.add_argument('--prefix', default='probe')
    p.add_argument('--flex', type=int, default=0)
    p.add_argument('--ingress', type=int, default=0)
    p.add_argument('--force', default='', help='Comma-separated SSA-value:tier constraints')
    p.add_argument('--late-residency', action='store_true', help='Minimize staged B[3,j] live gaps among equal costs')
    p.add_argument('--edge', default='', help='Extra precedence, as operation-index pairs before:after')
    p.add_argument('--prefer', default='', help='Comma-separated SSA values to free first')
    p.add_argument('--spine', type=int, default=0)
    p.add_argument('--radius', type=int, default=1)
    p.add_argument('--band', type=int, default=8)
    p.add_argument('--limit', type=int, default=15000)
    p.add_argument('--retain', type=int, default=12)
    p.add_argument('--repeats', type=int, default=1)
    p.add_argument('--slack', type=int, default=0)
    p.add_argument('--cutoff', type=int, default=668)
    p.add_argument('--seed-number', type=int, default=162)
    a = p.parse_args()
    assert 0 <= a.flex + a.ingress <= 42
    a.extra_edges = [tuple(map(int,x.split(':'))) for x in a.edge.split(',') if x]
    a.forced = {int(v): (int(t),) for v,t in (x.split(':') for x in a.force.split(',') if x)}
    preferred = set(map(int,filter(None,a.prefer.split(',')))) | a.forced.keys()
    rng = random.Random(a.seed_number)
    pg, address = ea.parse_ir_to_ssa(a.seed.read_text())
    base = ea.verify_and_score_ir(a.seed.read_text())
    tiers = [ea.addr_cost(address[v]) for v in range(len(address))]
    semantic = ea.decompile_semantics(pg) if a.late_residency else {}
    a.marked = {op.dest for op in pg.ops if op.code == 'copy'
                and semantic.get(op.dest, ())[:2] == ('B',3)}
    lifetime = ea.extract_liveness_and_cliques(pg)
    _, birth, end, reads, _, _ = lifetime
    print('control', base, flush=True)
    windows = [tuple(map(int, x.split(':'))) for x in a.windows.split(',')]
    seen = {tuple(range(len(pg.ops)))}
    best = 9999
    best_residency = 9999
    counts = Counter()
    with subprocess.Popen([WORK/'frontier'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as solver:
        for repeat in range(a.repeats):
            for left, right in windows:
                assert 0 <= left < right <= len(pg.ops) and right-left < 64
                indices = list(range(left,right))
                # Prefer multi-use values and intervals crossing the interior cut.
                midpoint = (left+right)//2
                priority = {
                    k: rng.random() + 2*(pg.ops[k].dest in preferred) + (0.3 if birth[pg.ops[k].dest] <= midpoint < end[pg.ops[k].dest] else 0)
                    + 0.12*reads[pg.ops[k].dest] for k in indices
                }
                flexible = {pg.ops[k].dest for k in sorted(indices,key=priority.get,reverse=True)[:a.flex]}
                ingress = [v for v in range(len(tiers)) if birth[v] <= left < end[v]]
                ingress.sort(key=lambda v: rng.random() + 2*(v in preferred) + 0.28*(end[v] <= right)
                             + 0.15*(tiers[v] <= 3) + 0.05*reads[v], reverse=True)
                flexible.update(ingress[:a.ingress])
                if not a.forced.keys() <= flexible:
                    raise ValueError('Forced value is outside the selected flexible domains')
                pinned = set(rng.sample(indices, min(a.spine,len(indices))))
                paths, (states, merges, trimmed, wins) = query(
                    solver, pg, lifetime, tiers, left, right, flexible, set(indices)-pinned, a)
                print('window',repeat,left,right,states,merges,trimmed,wins,
                      [delta for _,_,delta in paths], flush=True)
                for order, assigned, delta in paths:
                    if tuple(order) in seen and delta+base >= best:
                        continue
                    seen.add(tuple(order))
                    q, ir, score = replay(pg,order,assigned)
                    assert score == base+delta, (score,base,delta)
                    placement, opt, exact = ea.solve_tier_exact(
                        q, cutoff=min(score+1,a.cutoff), max_tier=8, time_limit=0.7)
                    counts[(opt,bool(placement),exact)] += 1
                    if placement:
                        ir = ea.emit_ir_from_ssa(q,placement)
                        score = ea.verify_and_score_ir(ir)
                        assert score == opt
                    mapped = {pg.ops[k].dest: 32+i for i,k in enumerate(order)}
                    qlife = ea.extract_liveness_and_cliques(q)
                    residency = sum(qlife[2][mapped[v]]-qlife[1][mapped[v]] for v in a.marked)
                    if (score,residency) < (best,best_residency):
                        best, best_residency = score, residency
                        (WORK/f'{a.prefix}_best.ir').write_text(ir)
                        print('best',score, 'residency',residency,'order',order[left:right],flush=True)
    print('summary',best,len(seen)-1,dict(counts),flush=True)


if __name__ == '__main__':
    main()
