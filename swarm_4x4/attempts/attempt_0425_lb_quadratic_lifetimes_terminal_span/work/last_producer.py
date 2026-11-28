"""Test last-live-producer extraction and exact-value transport on real SSA traces."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(next(Path('../').glob('attempt_0365_*/work')).resolve()))
from two_dual_flow import annihilators, basis, contract
from dependency_paths import build, disjoint


def contains(rows, value):
    return len(basis([*rows.values(), value])) == len(rows)


def probe(path):
    score, states, args, kinds, _, quad, outputs, linear = build(path, with_linear=True)
    last_use = dict.fromkeys(outputs, len(states))
    pure = [{} for _ in states]
    for j in reversed(args):
        pure[j-1] = pure[j].copy()
        for v, _ in args[j]:
            last_use.setdefault(v, j)
            if not quad[v]:
                pure[j-1] = basis([*pure[j-1].values(), linear[v]])
    live = [[v for v in mem.values() if last_use.get(v, 0) > cut]
            for cut, mem in enumerate(states)]
    head = max(i for i, rows in enumerate(pure) if len(rows) == 32) + 1
    z = next(annihilators(pure[head]))
    qz = {v: contract(z, q) for v, q in quad.items()}
    head_seed = qz[head] if kinds[head] == 'mul' else 0
    start = max(j for j in range(1, head)
                if kinds[j] == 'mul' and qz[j] and j in live[j])
    output_rank = len(basis(qz[v] for v in outputs))
    assert output_rank >= 4
    # No live product strictly between the last projected producer and head
    # can add a projected quadratic channel, even if it recomputes old data.
    for i in range(start, head):
        cut_rank = len(basis(linear[v] | qz[v] << 32 for v in live[i]))
        assert cut_rank >= 32 + output_rank - bool(head_seed)
    second = next(i for i in range(head, len(states)) if len(pure[i]) < 31)
    pair = [z, next(t for t in annihilators(pure[second]) if t != z)]
    def project(q):
        return sum(contract(t, q) << (32*k) for k, t in enumerate(pair))
    cut = second-1
    ports = basis(linear[v] | project(quad[v]) << 32 for v in live[cut])
    carried = [j for j in dict.fromkeys([start, head])
               if contains(ports, project(quad[j]) << 32)]
    seed = project(quad[second]) if kinds[second] == 'mul' else 0
    qs = [project(quad[v]) for v in outputs]
    demands = [*qs, seed, *(project(quad[j]) for j in carried)]
    rank_floor = len(pure[cut]) + len(basis(demands)) - bool(seed)
    assert rank_floor <= len(live[cut])
    # Exact signed rank cannot exceed the structural vertex-disjoint path count.
    sinks = {('out', i) for i, v in enumerate(outputs) if qz[v]}
    edges = [(v, j) for j, src in args.items() if j > start and kinds[j] != 'mul'
             for v, _ in src if qz[v] and qz[j]]
    edges += [(v, ('out', i)) for i, v in enumerate(outputs) if qz[v]]
    paths = disjoint(edges, {v for v in live[start] if qz[v]}, sinks)
    assert paths >= output_rank - bool(head_seed)
    widths = [len(live[i]) for i in range(start, second)]
    prefix_wedge = contains(basis(linear[v] | qz[v] << 32 for v in live[head-1]),
                            qz[start] << 32)
    def exact_span(cut):
        return basis(linear[v] | quad[v] << 32 for v in live[cut])

    prefix_value = quad[start] << 32
    exact_first = contains(exact_span(head - 1), prefix_value)
    exact_after = contains(exact_span(head), prefix_value)
    exact_second = contains(exact_span(cut), prefix_value)
    first_missing = next((i for i in range(start, second)
                          if not contains(exact_span(i), prefix_value)), None)
    # The first-loss theorem uses the full span, even when the first
    # contraction alone still reports that the product is carried.
    loss_widths = None if first_missing is None else (
        len(live[first_missing - 1]), len(live[first_missing]))
    if max(widths[:head-start]) == 35 and output_rank == 4:
        for i in range(start, head):
            assert contains(exact_span(i), prefix_value)
    print(path.name, score, 'start/head/next', (start, head, second),
          'paths', paths, 'first projected carry', prefix_wedge,
          'full carry before/after/next, first missing',
          (exact_first, exact_after, exact_second, first_missing),
          'loss widths', loss_widths,
          'peak before/after first head', (max(widths[:head-start]), max(widths[head-start:], default=0)),
          'next cut: linear/output rank, carried, floor, actual',
          (len(pure[cut]), len(basis(qs)), carried, rank_floor, len(live[cut])), flush=True)


if __name__ == '__main__':
    for name in sys.argv[1:]:
        probe(Path(name))
