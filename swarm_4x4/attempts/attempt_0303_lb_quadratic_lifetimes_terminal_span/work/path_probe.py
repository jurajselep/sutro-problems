"""Independent path and rank check for the mixed and rank-two certificates."""
from pathlib import Path
from mixed_ports import bits, build, insert
from dependency_paths import disjoint, rank_mod
import sys

def probe(path):
    cost, states, args, kinds, dest, quad, ends, linear = build(path, with_linear=True)
    rows = {}
    for j in reversed(args):
        later = rows.copy()
        for v, _ in args[j]:
            if not quad[v]:
                insert(rows, linear[v])
        if len(rows) == 32:
            head = j
            break
    z = 1 << (min(set(range(1, 33)) - later.keys()) - 1)
    for i, row in sorted(later.items()):
        if (z & row).bit_count() % 2:
            z ^= 1 << (i-1)

    def contract(q):
        result = 0
        for monomial in bits(q):
            x, y = divmod(monomial, 32)
            if (z >> x) & 1:
                result ^= 1 << y
            if (z >> y) & 1:
                result ^= 1 << x
        return result

    # Later product events are charged as real instructions, but have zero
    # projected quadratic signal under this particular loss functional.
    assert all(contract(quad[i]) == 0 for i in args
               if i > head and kinds[i] == 'mul')
    starts = set(states[head-1].values())
    seeds = {head} if kinds[head] == 'mul' else set()
    edges, targets = [], []
    for i, sources in args.items():
        if i < head:
            continue
        if kinds[i] != 'mul':
            edges.extend((v,i) for v,_ in sources)
        for slot, (v, _) in enumerate(sources):
            if not quad[v]:
                target = ('read', i, slot)
                targets.append(target)
                edges.append((v, target))
    for j, v in enumerate(ends):
        target = ('exit', j)
        targets.append(target)
        edges.append((v, target))
    with_seed = disjoint(edges, starts | seeds, targets)
    without_seed = disjoint(edges, starts, targets)
    contracted_outputs = [contract(quad[v]) for v in ends]
    joint_rank = 32 + rank_mod([], contracted_outputs)
    selected_width = 32 + min(5, rank_mod([], contracted_outputs))
    assert with_seed >= joint_rank and without_seed >= joint_rank-len(seeds)
    # Repeat with quadratic signals only. Each source is an actual nonzero
    # projected cut version and each sink is an actual output port.
    quad_starts = {v for v in starts if contract(quad[v])}
    quad_seeds = {v for v in seeds if contract(quad[v])}
    quad_targets = {('exit', i) for i, v in enumerate(ends) if contract(quad[v])}
    quad_edges = [(u,v) for u,v in edges if contract(quad[u]) and
                  (v in quad_targets or isinstance(v, int) and contract(quad[v]))]
    quad_flow = disjoint(quad_edges, quad_starts, quad_targets)
    assert quad_flow >= joint_rank - 32 - len(quad_seeds)
    cheap = {v for a,v in states[head-1].items() if a <= 25 and v in quad_starts}
    print(path.name, 'output-only disjoint prefix paths', quad_flow,
          'cheap quadratic cut versions', len(cheap))
    retired = {v for v in starts if not any(u == v for u, _ in edges)}
    print(path.name, 'score', cost, 'head', head, 'demand rank', joint_rank,
          'disjoint paths with/without head', (with_seed, without_seed),
          'five-port floor', selected_width - len(seeds),
          'unused boundary vertices', len(retired))

if __name__ == '__main__':
    for path in map(Path, sys.argv[1:]):
        probe(path)
