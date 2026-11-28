"""Audit DP liveness against canonical SSA on independent random legal orders."""
import random
import sys

from frontier import WORK, Window, ea
from graph_path import enumerate_graph


def verify(window, rng):
    paths = set()
    for _ in range(500):
        states = [(0, window.initial)]
        order = []
        while states[-1][0] != window.full:
            i, done, live = rng.choice(list(window.neighbors(*states[-1])))
            order.append(i)
            states.append((done, live))
        if tuple(order) in paths:
            continue
        paths.add(tuple(order))
        program = window.reorder(order)
        n, start, end, _, _, _ = ea.extract_liveness_and_cliques(program)
        ops = window.pg.ops
        old_ids = [*range(32), *(op.dest for op in ops[:window.left]),
                   *(ops[window.left+i].dest for i in order),
                   *(op.dest for op in ops[window.right:])]
        assert len(old_ids) == n
        for depth, (_, live) in enumerate(states):
            gap = window.left + depth
            expected = sum(1 << old_ids[v] for v in range(n) if start[v] <= gap < end[v])
            assert live == expected, (gap, order)
    layers = enumerate_graph(window, 100000, 0, {})
    max_width = max(mask.bit_count() for mask in [
        *window.outside, *(live for layer in layers for _,live in layer)])
    print(window.left, window.right, 'orders', len(paths), 'states', sum(map(len,layers)),
          'max_width', max_width)


def describe(file):
    ir = file.read_text()
    pg, addresses = ea.parse_ir_to_ssa(ir)
    _, start, end, _, _, width = ea.extract_liveness_and_cliques(pg)
    score = ea.verify_and_score_ir(ir)
    print(file.name, 'score', score, 'span', sum(b-a for a,b in zip(start,end)),
          'width', width, 'max_address', max(addresses.values()))


if __name__ == '__main__':
    rng = random.Random(382)
    pg,_ = ea.parse_ir_to_ssa((WORK/'control.ir').read_text())
    for left,right in [(75,95),(76,95),(75,96),(108,128)]:
        verify(Window(pg,left,right), rng)
    describe(WORK/'control.ir')
    for path in sys.argv[1:]:
        describe(type(WORK)(path))
