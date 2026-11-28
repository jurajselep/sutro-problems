"""Enumerate ready orders and exact tiers, permitting boundary recoloring."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess

from probe import ea, WORK


def run(seed, widths, budget, retain, prefix, slack, stride, changes):
    raw = seed.read_text()
    pg, address = ea.parse_ir_to_ssa(raw)
    base = ea.verify_and_score_ir(raw)
    nv, birth, end, reads, _, _ = ea.extract_liveness_and_cliques(pg)
    tier = [ea.addr_cost(address[v]) for v in range(nv)]
    results = Counter()
    seen = set()
    best = 99999
    with subprocess.Popen([WORK / 'tier_dp'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as solver:
        for width in widths:
            for left in range(0, len(pg.ops)-width+1, stride):
                right = left+width
                ops = pg.ops[left:right]
                inputs = {s for op in ops for s in op.srcs if birth[s] <= left}
                incoming = sorted(inputs | {v for v in range(nv) if birth[v] <= left < end[v]})
                values = incoming + [op.dest for op in ops]
                ids = {s: v for v, s in enumerate(values)}
                movable = {v for v in incoming if end[v] <= right} | {op.dest for op in ops}
                # Gap index g means the memory immediately after operation g.
                residual = [[1, 3, 5, 7, 9, 11, 13] for _ in range(len(pg.ops)+1)]
                for v in range(nv):
                    if v not in movable:
                        for gap in range(birth[v], end[v]):
                            residual[gap][tier[v]-1] -= 1
                permanent = residual[left]
                assert all(row == permanent for row in residual[left:right+1])
                cost = sum(reads[v]*tier[v] for v in movable)
                rows = [[width, len(incoming), cost+slack, changes, budget, retain], permanent]
                for v in values:
                    if v not in movable:
                        rows.append([tier[v], 0, -2, 0])
                    elif birth[v] <= left:
                        outside = map(min, zip(*residual[birth[v]:left+1]))
                        rows.append([tier[v], reads[v], -1, birth[v], *outside])
                    elif end[v] > right:
                        outside = map(min, zip(*residual[right:end[v]]))
                        rows.append([tier[v], reads[v], 1, end[v], *outside])
                    else:
                        rows.append([tier[v], reads[v], 0, 0])
                rows += [[len(op.srcs), *(ids[s] for s in op.srcs)] for op in ops]
                solver.stdin.write(''.join(' '.join(map(str, row))+'\n' for row in rows))
                solver.stdin.flush()
                witnesses = []
                for row in solver.stdout:
                    tag, *fields = row.split()
                    info = list(map(int, fields))
                    if tag == 'end':
                        results[('window', bool(info[3]))] += 1
                        results['states'] += info[1]
                        results['merges'] += info[2]
                        results['starts'] += info[4]
                        if witnesses and info[0] < cost:
                            print('local improvement', left, right, cost, info, flush=True)
                        break
                    witnesses.append(info)
                else:
                    raise RuntimeError('solver exited before finishing window')
                for score, *path in witnesses:
                    order, assigned = path[:width], path[width:]
                    if score != info[0] or (score == cost and order == list(range(width))):
                        continue
                    global_order = list(range(left))+[left+i for i in order]+list(range(right,len(pg.ops))
                    )
                    key = tuple(global_order)
                    if key in seen and base+score-cost >= best:
                        continue
                    seen.add(key)
                    final_tier = tier.copy()
                    for v,t in zip(values,assigned,strict=True):
                        if t:
                            final_tier[v] = t
                    renumber = dict(enumerate(range(32)))
                    renumber.update({pg.ops[k].dest: 32+i for i,k in enumerate(global_order)})
                    q = ea.canonicalize_ssa(ea.SSAProgram([pg.ops[k] for k in global_order],pg.outputs))
                    n, b, e, r, cliques, _ = ea.extract_liveness_and_cliques(q)
                    new_tier = [0]*n
                    for v, u in renumber.items():
                        new_tier[u]=final_tier[v]
                    placement = ea.color_tiers_fast(n,b,e,r,new_tier)
                    ir = ea.emit_ir_from_ssa(q,placement)
                    actual = ea.verify_and_score_ir(ir)
                    assert actual == base+score-cost, (actual, base, score, cost)
                    results[('replay', actual)] += 1
                    if actual < best:
                        best = actual
                        (WORK / f'{prefix}_best.ir').write_text(ir)
                        print('best changed', best, left, right, flush=True)
                    (WORK / f'{prefix}_{left}_{right}_{len(seen)}.ir').write_text(ir)
            print(width, dict(results), flush=True)
        solver.stdin.close()


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('seed', type=Path)
    p.add_argument('widths', type=int, nargs='+')
    p.add_argument('--budget', type=int, default=25000)
    p.add_argument('--retain', type=int, default=8)
    p.add_argument('--prefix', default='tier')
    p.add_argument('--slack', type=int, default=0)
    p.add_argument('--stride', type=int, default=1)
    p.add_argument('--changes', type=int, default=2)
    a = p.parse_args()
    run(a.seed,a.widths,a.budget,a.retain,a.prefix,a.slack,a.stride,a.changes)
