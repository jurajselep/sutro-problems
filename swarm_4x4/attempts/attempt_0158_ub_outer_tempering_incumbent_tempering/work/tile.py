"""Single closed Winograd tile with residual products folded into output trees."""
import itertools as it
import random
import sys
from pathlib import Path

sys.path.insert(0, str(next(Path('../').glob('attempt_0084*/work')).resolve()))
from search import base, sem, tiles, gadget, schedule, measure, breakdown, SSAOp, SSAProgram
from search import canonicalize_ssa, verify_and_score_ir

tiles = sorted(tiles, key=lambda tile: max(tile[3]) - min(tile[3]))

def context(tile_index, flips, kind, forms=None):
    tile = tiles[tile_index]
    new = gadget(tile, flips, kind)
    roots = set(tile[3])
    removed = roots | {s for op in base.ops if op.dest in roots for s in op.srcs}
    old = [op for op in base.ops if op.dest not in removed]
    if forms is not None:
        output_set = {sem[root][1] for root in roots}
        old = [op for op in old if not (op.code == 'add' and sem[op.dest][1] in output_set)]
        graph = {op.dest: op for op in new}
        fresh = max(graph) + 1
        for root, (order, shape) in zip(tile[3], forms):
            _, output, mask = sem[root]
            final = base.outputs[output]
            residuals = [op.dest for op in old if op.code == 'mul'
                         and sem[op.dest][1] == output and not (mask & sem[op.dest][2])]
            op = graph.pop(root)
            leaves = [*op.srcs, *residuals]
            negative = op.srcs[1] if op.code == 'sub' else None
            terms = [(leaves[i], -1 if leaves[i] == negative else 1) for i in order]
            if shape == 0:
                tree = (((terms[0], terms[1]), terms[2]), terms[3])
            else:
                tree = ((terms[0], terms[1]), (terms[2], terms[3]))

            def compile_tree(node, dest=None):
                nonlocal fresh
                if isinstance(node[0], int):
                    return node
                a, sign_a = compile_tree(node[0])
                b, sign_b = compile_tree(node[1])
                if sign_a < sign_b:
                    a, b, sign_a, sign_b = b, a, sign_b, sign_a
                if dest is None:
                    dest = fresh
                    fresh += 1
                graph[dest] = SSAOp('add' if sign_a == sign_b else 'sub', dest, (a,b))
                return dest, sign_a

            assert compile_tree(tree, final)[1] == 1
        new = list(graph.values())
    return old, new

def priorities(new, offsets):
    definitions = {op.dest: op for op in new}
    preferred = {}
    def demand(value, time):
        if time >= preferred.get(value, float('inf')):
            return
        preferred[value] = time
        if value in definitions:
            for src in definitions[value].srcs:
                demand(src, time - .1)
    for op in new:
        if op.dest < 32+len(base.ops):
            demand(op.dest, op.dest)
    return [preferred.get(op.dest, 170) + dx for op,dx in zip(new, offsets)]

def planned(old, new, offsets, routes):
    # Keep residual products in incumbent order. An insertion can wait for
    # old operands even when one of its tile-only ancestors was ready earlier.
    pos = dict(zip((op.dest for op in old), range(len(old))))
    definitions = {op.dest: op for op in new}
    earliest = {}
    def available(v):
        if v not in earliest:
            earliest[v] = (max(available(s) for s in definitions[v].srcs)
                           if v in definitions else pos.get(v, -1))
        return earliest[v]
    pref = priorities(new, offsets)
    placement = [max(p, old[available(op.dest)+1].dest if available(op.dest)+1 < len(old)
                     else old[-1].dest+1) for p,op in zip(pref,new)]
    return schedule(old, new, placement, routes)

if __name__ == '__main__':
    identity = ((0,2,1,3), 0)
    old, new = context(1, (0,0,0), 'winograd', [identity]*4)
    prog = planned(old, new, [0]*len(new), {})
    ir, cost, exact = measure(prog, limit=4)
    assert ir
    Path('work/first.ir').write_text(ir)
    print('tile',tiles[1], 'score', cost, 'exact', exact, breakdown(ir), flush=True)
