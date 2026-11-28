"""Shear common proper subtrees and replay their copy-only dominators."""
import argparse
from collections import Counter, defaultdict
from itertools import permutations
from pathlib import Path

from shear import W, ea


def proposals(base, physical):
    semantics = ea.decompile_semantics(base)
    birth = {op.dest: i for i, op in enumerate(base.ops)}
    last = {v: i for i, op in enumerate(base.ops) for v in op.srcs}
    tagged = {tag: v for v, tag in semantics.items() if tag[0] == 'C'}
    next_value = 32 + len(base.ops)
    for axis in ('row', 'col'):
        for partner, target in permutations(range(4), 2):
            for mask in range(1, 15):
                recoveries = []
                for lane in range(4):
                    p, q = ((4*partner+lane, 4*target+lane) if axis == 'row'
                            else (4*lane+partner, 4*lane+target))
                    if ('C', p, mask) in tagged and ('C', q, mask) in tagged:
                        recoveries.append((p, q, tagged['C', p, mask], tagged['C', q, mask]))
                if not recoveries:
                    continue
                for timing in ('first', 'last-anchor-read'):
                    insert = defaultdict(list)
                    route = {}
                    encode = {}
                    corrected = {}
                    dest = next_value
                    for k in range(4):
                        bit = 1 << k
                        if not mask & bit:
                            continue
                        multiplies = [tagged['C', q, bit] for _, q, _, _ in recoveries]
                        cut = min(birth[v] for v in multiplies)
                        target_tag = ('A', target, k) if axis == 'row' else ('B', k, target)
                        anchor_tag = ('A', partner, k) if axis == 'row' else ('B', k, partner)
                        target_src = next(v for v in base.ops[cut].srcs if semantics[v] == target_tag)
                        aliases = [v for v, tag in semantics.items()
                                   if tag == anchor_tag and birth.get(v, -1) < cut]
                        anchor = min(aliases, key=lambda v: (last[v] < cut,
                                      ea.addr_cost(physical[v]), -last[v]))
                        if timing == 'last-anchor-read':
                            cut = max(birth.get(target_src, -1)+1, min(cut, last[anchor]))
                        insert[cut].append(ea.SSAOp('sub', dest, (target_src, anchor)))
                        encode[dest] = target_src
                        for v in multiplies:
                            route[v] = (target_tag, dest)
                        dest += 1
                    for p, q, a, b in recoveries:
                        cut = max(birth[a], birth[b])+1
                        # The parent must see the corrected value.
                        if cut > last[b]:
                            break
                        insert[cut].append(ea.SSAOp('add', dest, (b, a)))
                        encode[dest] = b
                        corrected[b] = dest
                        dest += 1
                    else:
                        operations = []
                        for i, op in enumerate(base.ops):
                            operations.extend(insert[i])
                            srcs = tuple(corrected.get(v, v) for v in op.srcs)
                            if op.dest in route:
                                tag, difference = route[op.dest]
                                srcs = tuple(difference if semantics[v] == tag else v for v in op.srcs)
                            operations.append(ea.SSAOp(op.code, op.dest, srcs))
                        operations.extend(insert[len(base.ops)])
                        trace = ea.SSAProgram(operations, base.outputs)
                        copy_trace = ea.SSAProgram([
                            ea.SSAOp('copy', op.dest, (encode[op.dest],))
                            if op.dest in encode else op for op in operations
                        ], base.outputs)
                        yield (axis, partner, target, mask, len(recoveries), timing), trace, copy_trace


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument('--anchor', type=Path, default=W/'control.ir')
    parser.add_argument('--label', default='subtree')
    args = parser.parse_args()
    base, physical = ea.parse_ir_to_ssa(args.anchor.read_text())
    seen = set()
    counts = Counter()
    best = {'shear': float('inf'), 'copy': float('inf')}
    for info, shear, copy in proposals(base, physical):
        trace = ea.canonicalize_ssa(shear)
        key = (tuple(trace.ops), trace.outputs)
        if key in seen:
            continue
        seen.add(key)
        for name, program in [('shear', trace), ('copy', ea.canonicalize_ssa(copy))]:
            peak = ea.extract_liveness_and_cliques(program)[-1]
            assignment, score, exact = ea.solve_tier_exact(program, max_tier=(peak+2)//2, time_limit=3)
            counts[name, exact, score] += 1
            if assignment:
                ir = ea.emit_ir_from_ssa(program, assignment)
                assert ea.verify_and_score_ir(ir) == score
                if score < best[name]:
                    best[name] = score
                    (W/f'{args.label}_{name}_best.ir').write_text(ir)
                    print('best', name, score, exact, info, flush=True)
            print('trace', name, score, exact, info, flush=True)
    print('summary', len(seen), best, dict(sorted(counts.items())), flush=True)


if __name__ == '__main__':
    run()
