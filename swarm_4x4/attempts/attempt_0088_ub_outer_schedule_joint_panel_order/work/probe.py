"""Run pinned-boundary frontier DP and replay witnesses in physical Sutro IR."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess
import sys

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[3]
sys.path[:0] = [str(ROOT), str(next((ROOT / 'swarm_4x4/attempts').glob('attempt_0075*/work')))]
import exact_alloc as ea


def run(seed, widths, budget, retain, prefix, slack, stride):
    raw = seed.read_text()
    pg, address = ea.parse_ir_to_ssa(raw)
    base = ea.verify_and_score_ir(raw)
    lines = raw.strip().splitlines()
    results = Counter()
    seen = set()
    best = 99999
    with subprocess.Popen([WORK / 'window_dp'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as solver:
        for width in widths:
            for left in range(0, len(pg.ops)-width+1, stride):
                right = left+width
                ops = pg.ops[left:right]
                inputs = {s for op in ops for s in op.srcs if s < left+32}
                future = {s for op in pg.ops[right:] for s in op.srcs} | set(pg.outputs)
                incoming = sorted(inputs | {s for s in future if s < left+32})
                values = incoming + [op.dest for op in ops]
                ids = {s: v for v, s in enumerate(values)}
                cost = sum(ea.addr_cost(address[s]) for op in ops for s in op.srcs)
                cap = max(36, max(address.values()))
                rows = [[width, len(incoming), cap, cost+slack, budget, retain]]
                rows += [[address[s], address[s] if s in future else 0] for s in values]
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
                        if witnesses and info[0] < cost:
                            print('local improvement', left, right, cost, info, flush=True)
                        break
                    witnesses.append(info)
                else:
                    raise RuntimeError('solver exited before finishing window')
                for score, *path in witnesses:
                    order, assigned = path[:width], path[width:]
                    if score != info[0] or order == list(range(width)):
                        continue
                    physical = {s: address[s] for s in incoming}
                    emitted = []
                    for k, dst in zip(order, assigned, strict=True):
                        op = ops[k]
                        args = [dst, *(physical[s] for s in op.srcs)]
                        emitted.append(f'{op.code} '+','.join(map(str, args)))
                        physical[op.dest] = dst
                    ir = '\n'.join(lines[:left+1] + emitted + lines[right+1:])+'\n'
                    if ir in seen:
                        continue
                    seen.add(ir)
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
    p.add_argument('--retain', type=int, default=4)
    p.add_argument('--prefix', default='probe')
    p.add_argument('--slack', type=int, default=0)
    p.add_argument('--stride', type=int, default=1)
    args = p.parse_args()
    run(args.seed, args.widths, args.budget, args.retain, args.prefix, args.slack, args.stride)
