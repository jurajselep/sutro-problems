"""Exact GF(2) quadratic SSA flow. Run from the attempt directory."""
from collections import Counter, deque
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from matmul import score_4x4
from matmul.matmul import _parse


def insert(basis, vector):
    while vector:
        pivot = vector.bit_length()
        if pivot not in basis:
            basis[pivot] = vector
            return 1
        vector ^= basis[pivot]
    return 0


def rank_mod(generators, vectors):
    basis = {}
    for value in generators:
        insert(basis, value)
    return sum(insert(basis, value) for value in vectors)


def bits(value):
    while value:
        first = value & -value
        yield first.bit_length() - 1
        value ^= first


def build(path, *, with_linear=False):
    ir = path.read_text()
    cost = score_4x4(ir)
    inputs, ops, outputs = _parse(ir)
    linear = {-(i + 1): 1 << i for i in range(len(inputs))}
    quad = dict.fromkeys(linear, 0)
    mem = {addr: -(i + 1) for i, addr in enumerate(inputs)}
    states, args, kinds, dsts = [dict(mem)], {}, {}, {}
    for i, (op, (dst, *addresses)) in enumerate(ops, 1):
        if op != 'copy' and len(addresses) == 1:
            addresses.insert(0, dst)
        parents = [mem[a] for a in addresses]
        args[i] = list(zip(parents, addresses))
        kinds[i], dsts[i] = op, dst
        if op == 'mul':
            left, right = parents
            assert not quad[left] and not quad[right]
            q = 0
            for x in bits(linear[left]):
                for y in bits(linear[right]):
                    if x != y:
                        q ^= 1 << (32 * min(x, y) + max(x, y))
            linear[i], quad[i] = 0, q
        elif op == 'copy':
            parent, = parents
            linear[i], quad[i] = linear[parent], quad[parent]
        else:
            left, right = parents
            linear[i], quad[i] = linear[left] ^ linear[right], quad[left] ^ quad[right]
        mem[dst] = i
        states.append(dict(mem))
    trace = cost, states, args, kinds, dsts, quad, [mem[a] for a in outputs]
    return (*trace, linear) if with_linear else trace


def disjoint(edges, starts, ends):
    """Return maximum flow with unit capacities on vertices."""
    capacity = {}
    adj = {}
    def arc(u, v, cap):
        capacity[u, v] = cap
        capacity.setdefault((v, u), 0)
        adj.setdefault(u, set()).add(v)
        adj.setdefault(v, set()).add(u)

    vertices = set(starts) | set(ends)
    for u, v in edges:
        vertices.update((u, v))
        arc((u, 1), (v, 0), 16)
    for v in vertices:
        arc((v, 0), (v, 1), 1)
    source, sink = ('source', 0), ('sink', 0)
    for v in starts:
        arc(source, (v, 0), 1)
    for v in ends:
        arc((v, 1), sink, 1)
    flow = 0
    while True:
        pred = {source: None}
        todo = deque([source])
        while todo and sink not in pred:
            u = todo.popleft()
            for v in adj.get(u, ()):
                if v not in pred and capacity[u, v]:
                    pred[v] = u
                    todo.append(v)
        if sink not in pred:
            return flow
        v = sink
        while v != source:
            u = pred[v]
            capacity[u, v] -= 1
            capacity[v, u] += 1
            v = u
        flow += 1


def cuts(path, thresholds=(4, 9, 16, 25)):
    cost, states, args, kinds, dsts, quad, ends = build(path)
    summaries = {}
    for s in thresholds:
        rows = []
        for cut, mem in enumerate(states):
            # A persistent expensive output can reach exit for free in this
            # test. Any later instruction reading it still has an operand edge.
            final = {v for v in ends if v <= cut and dsts[v] > s}
            starts = {v for v in mem.values() if quad[v]} - final
            targets = set(ends) - final
            suffix_products = [quad[v] for v in kinds if v > cut and kinds[v] == 'mul']
            residual = rank_mod(suffix_products + [quad[v] for v in final],
                                [quad[v] for v in targets])
            edges = [(u, v) for v, parents in args.items()
                     if v > cut and kinds[v] != 'mul' and quad[v]
                     for u, _ in parents if quad[u]]
            flow = disjoint(edges, starts, targets)
            assert residual <= flow, (path, s, cut, residual, flow)
            cheap = sum(a <= s and v in starts for a, v in mem.items())
            expensive_uses = sum(u in starts and a > s for v, parents in args.items()
                                 if v > cut for u, a in parents)
            assert flow <= cheap + expensive_uses
            rows.append((cut, residual, flow, cheap, expensive_uses))
        excess = max(max(0, flow - cheap) for _, _, flow, cheap, _ in rows)
        semantic = max(max(0, rank - cheap) for _, rank, _, cheap, _ in rows)
        strict = sum(flow > rank for _, rank, flow, _, _ in rows)
        terminal = max((i for i in kinds if kinds[i] == 'mul' and dsts[i] <= s), default=0)
        summaries[s] = (semantic, excess, strict, rows[terminal])
    return cost, summaries


if __name__ == '__main__':
    for name in sys.argv[1:]:
        cost, result = cuts(Path(name))
        print(Path(name).name, cost)
        for tier, (semantic, excess, strict, terminal) in result.items():
            print(f'  {tier:2}: rank excess={semantic:2} flow excess={excess:2} '
                  f'strict cuts={strict:3} terminal={terminal}')
